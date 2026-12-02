#![forbid(unsafe_code)]

//! WASI 0.2 Capability Sandbox Policy & Safe Host Handlers (`crates/axiom-ffi`).
//!
//! Provides `#![forbid(unsafe_code)]`, fail-closed runtime enforcement for AXIOM v7.0
//! capability-gated I/O (`fs.read`, `fs.write`, `net.http`, `io`, `clock`):
//! - **Capability Token Gate**: Every host call verifies the required capability is present in
//!   `manifest_allowed_capabilities` (populated from a TCB-verified `HumanTrustManifest`).
//! - **Filesystem Jail (`allow_dirs`)**: Rejects `..` traversal, absolute escapes, Windows ADS,
//!   and symlinks / Windows NTFS junctions escaping the jail; enforces `max_file_bytes <= 16 MiB`
//!   and strict UTF-8 validation.
//! - **Allowlisted HTTP/1.1 & Pure-Rust TLS 1.3 (`allow_hosts` / `allow_routes`)**: Default-deny
//!   all outbound hosts; supports both `http://` and pure-Rust `rustls` TLS 1.3 (`https://`),
//!   fine-grained method/path-prefix allowlists, SSRF & DNS-rebinding private-IP blocking,
//!   zero-secret host credential header injection, `<= 10 s` overall deadline, `<= 4 MiB` response
//!   cap, and strict `3xx` redirect allowlist + anti-downgrade enforcement.
//! - **Captured Stdio & Monotonic Clock**: Buffered `io_print`/`io_read_line` and monotonic (or
//!   deterministic test-seeded) `clock_now_ms`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream, ToSocketAddrs};
use std::path::{Component, Path, PathBuf, Prefix};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use base64::Engine as _;
use serde::{Deserialize, Serialize};
use zeroize::Zeroizing;

use crate::error::FfiError;

/// Canonical capability identifier for jailed filesystem reads (`Cap<"fs.read">`).
pub const CAP_FS_READ: &str = "fs.read";
/// Canonical capability identifier for jailed filesystem writes (`Cap<"fs.write">`).
pub const CAP_FS_WRITE: &str = "fs.write";
/// Canonical capability identifier for allowlisted HTTP calls (`Cap<"net.http">`).
pub const CAP_NET_HTTP: &str = "net.http";
/// Canonical capability identifier for sandboxed stdio (`Cap<"io">`).
pub const CAP_IO: &str = "io";
/// Canonical capability identifier for monotonic clock reads (`Cap<"clock">`).
pub const CAP_CLOCK: &str = "clock";

/// Default and hard upper bound on jailed file reads/writes (`16 MiB`).
pub const DEFAULT_MAX_FILE_BYTES: usize = 16 * 1024 * 1024;
pub const HARD_MAX_FILE_BYTES: usize = 16 * 1024 * 1024;

/// Default and hard upper bound on HTTP connect/read/write deadline (`10 s`).
pub const DEFAULT_HTTP_TIMEOUT_MS: u64 = 10_000;
pub const HARD_MAX_HTTP_TIMEOUT_MS: u64 = 10_000;

/// Default and hard upper bound on HTTP response size (`4 MiB`).
pub const DEFAULT_MAX_HTTP_RESPONSE_BYTES: usize = 4 * 1024 * 1024;
pub const HARD_MAX_HTTP_RESPONSE_BYTES: usize = 4 * 1024 * 1024;

/// Default maximum allowlisted HTTP redirects per request.
pub const DEFAULT_MAX_HTTP_REDIRECTS: usize = 5;
const HARD_MAX_HTTP_REDIRECTS: usize = 10;
const MAX_HTTP_HEADER_BYTES: usize = 64 * 1024;

/// Default maximum buffered stdio output bytes (`16 MiB`).
pub const DEFAULT_MAX_STDIO_BYTES: usize = 16 * 1024 * 1024;

/// Default maximum outbound HTTP requests per sandbox invocation (`AG-22`).
pub const DEFAULT_MAX_HTTP_REQUESTS: usize = 32;
/// Default maximum filesystem read/write operations per sandbox invocation (`AG-22`).
pub const DEFAULT_MAX_FS_OPS: usize = 256;
/// Default maximum cumulative bytes written via `fs_write_str` per sandbox invocation (`AG-22`).
pub const DEFAULT_MAX_TOTAL_WRITTEN_BYTES: usize = 16 * 1024 * 1024;

fn default_max_http_requests() -> usize {
    DEFAULT_MAX_HTTP_REQUESTS
}

fn default_max_fs_ops() -> usize {
    DEFAULT_MAX_FS_OPS
}

fn default_max_total_written_bytes() -> usize {
    DEFAULT_MAX_TOTAL_WRITTEN_BYTES
}

/// Structured error type returned by `CapabilitySandboxPolicy` and `WasiCapabilityHost`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, thiserror::Error)]
pub enum SandboxPolicyError {
    #[error("Unauthorized capability: '{capability}' is not granted by verified manifest")]
    UnauthorizedCapability { capability: String },

    #[error("Filesystem jail escape rejected for path '{path}': {reason}")]
    PathEscape { path: String, reason: String },

    #[error("File size {bytes} exceeds sandbox limit of {max_bytes} bytes")]
    FileTooLarge { bytes: usize, max_bytes: usize },

    #[error("Invalid UTF-8 payload in {context}")]
    InvalidUtf8 { context: String },

    #[error("Filesystem I/O error on '{path}': {message}")]
    FsIoError { path: String, message: String },

    #[error("Outbound HTTP host '{host_port}' is not in allow_hosts")]
    HostNotAllowed { host_port: String },

    #[error(
        "HTTP redirect from '{from_host}' to '{location}' targets disallowed host '{target_host}'"
    )]
    RedirectHostNotAllowed {
        from_host: String,
        target_host: String,
        location: String,
    },

    #[error("HTTP redirect limit exceeded (max {max_redirects})")]
    TooManyRedirects { max_redirects: usize },

    #[error("Invalid HTTP URL '{url}': {reason}")]
    InvalidUrl { url: String, reason: String },

    #[error("HTTP request to '{host_port}' timed out after {timeout_ms} ms")]
    HttpTimeout { host_port: String, timeout_ms: u64 },

    #[error("HTTP response size {bytes} exceeds sandbox limit of {max_bytes} bytes")]
    ResponseTooLarge { bytes: usize, max_bytes: usize },

    #[error("HTTP server returned non-2xx status {status}")]
    HttpStatusError { status: u16, body: String },

    #[error("HTTP transport error: {message}")]
    HttpTransportError { message: String },

    #[error("Sandboxed stdin reached EOF (no queued input lines)")]
    StdinEof,

    #[error("Sandboxed stdout buffer limit ({max_bytes} bytes) exceeded")]
    StdioBufferExceeded { max_bytes: usize },

    #[error("Outbound HTTP host '{host_port}' resolved to blocked private/internal IP '{ip}'")]
    PrivateIpBlocked { host_port: String, ip: String },

    #[error("Outbound HTTP route '{method} {url}' is not permitted by allow_routes")]
    RouteNotAllowed { method: String, url: String },
}

impl SandboxPolicyError {
    /// Stable non-zero numeric error code returned to Wasm/Native `Result<..., u64>` guests.
    pub fn error_code(&self) -> u64 {
        match self {
            Self::UnauthorizedCapability { .. } => 1,
            Self::PathEscape { .. } => 2,
            Self::FileTooLarge { .. } => 3,
            Self::InvalidUtf8 { .. } => 4,
            Self::FsIoError { .. } => 5,
            Self::HostNotAllowed { .. } => 6,
            Self::RedirectHostNotAllowed { .. } => 7,
            Self::TooManyRedirects { .. } => 8,
            Self::InvalidUrl { .. } => 9,
            Self::HttpTimeout { .. } => 10,
            Self::ResponseTooLarge { .. } => 11,
            Self::HttpStatusError { .. } => 12,
            Self::HttpTransportError { .. } => 13,
            Self::StdinEof => 14,
            Self::StdioBufferExceeded { .. } => 15,
            Self::PrivateIpBlocked { .. } => 16,
            Self::RouteNotAllowed { .. } => 17,
        }
    }

    /// Stable AXIOM diagnostic code for structured telemetry and CLI reporting.
    pub fn diagnostic_code(&self) -> &'static str {
        match self {
            Self::UnauthorizedCapability { .. } => "E0302_UNAUTHORIZED_CAPABILITY",
            Self::PathEscape { .. } => "E0712_SANDBOX_PATH_ESCAPE",
            Self::FileTooLarge { .. } => "E0713_SANDBOX_FILE_TOO_LARGE",
            Self::InvalidUtf8 { .. } => "E0714_SANDBOX_INVALID_UTF8",
            Self::FsIoError { .. } => "E0715_SANDBOX_FS_IO_ERROR",
            Self::HostNotAllowed { .. } => "E0716_SANDBOX_HOST_NOT_ALLOWED",
            Self::RedirectHostNotAllowed { .. } => "E0717_SANDBOX_REDIRECT_ESCAPE",
            Self::TooManyRedirects { .. } => "E0718_SANDBOX_TOO_MANY_REDIRECTS",
            Self::InvalidUrl { .. } => "E0719_SANDBOX_INVALID_URL",
            Self::HttpTimeout { .. } => "E0720_SANDBOX_HTTP_TIMEOUT",
            Self::ResponseTooLarge { .. } => "E0721_SANDBOX_HTTP_RESPONSE_TOO_LARGE",
            Self::HttpStatusError { .. } => "E0722_SANDBOX_HTTP_STATUS_ERROR",
            Self::HttpTransportError { .. } => "E0723_SANDBOX_HTTP_TRANSPORT_ERROR",
            Self::StdinEof => "E0724_SANDBOX_STDIN_EOF",
            Self::StdioBufferExceeded { .. } => "E0725_SANDBOX_STDIO_LIMIT",
            Self::PrivateIpBlocked { .. } => "E0726_SANDBOX_PRIVATE_IP_BLOCKED",
            Self::RouteNotAllowed { .. } => "E0727_SANDBOX_ROUTE_NOT_ALLOWED",
        }
    }
}

impl From<SandboxPolicyError> for FfiError {
    fn from(err: SandboxPolicyError) -> Self {
        match err {
            SandboxPolicyError::UnauthorizedCapability { capability } => {
                FfiError::MissingCapability {
                    required_capability: format!("Cap<\"{capability}\">"),
                    interface: capability,
                }
            }
            other => FfiError::SanitizerViolation {
                message: format!("{}: {other}", other.diagnostic_code()),
            },
        }
    }
}

/// Decoded HTTP/1.1 response from the sandboxed pure-Rust client.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HttpResponse {
    pub status: u16,
    pub headers: BTreeMap<String, String>,
    pub body: String,
    pub final_host_port: String,
    pub redirects_followed: usize,
}

/// Fine-grained outbound HTTP/HTTPS route allowlist entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AllowedHttpRoute {
    /// Exact lowercase URL scheme (`"http"` or `"https"`).
    pub scheme: String,
    /// Allowed HTTP method (case-insensitive, e.g. `"GET"`, `"POST"`, or `"*"`).
    pub method: String,
    /// Exact `host:port` (or `host`, which normalizes with default port `80` / `443`).
    pub host_port: String,
    /// Clean `/`-boundary URL path prefix (e.g. `"/v1/refunds"`).
    pub path_prefix: String,
    /// Optional maximum request body size in bytes permitted on this route.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_request_bytes: Option<usize>,
    /// Optional explicit `Content-Type` header for POST requests matching this route
    /// (defaults to `"application/json"` when omitted; e.g. `"application/x-www-form-urlencoded"` for Stripe).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub content_type: Option<String>,
}

impl AllowedHttpRoute {
    /// Constructs a new fine-grained outbound HTTP/HTTPS route allowlist entry.
    pub fn new(
        scheme: impl Into<String>,
        method: impl Into<String>,
        host_port: impl Into<String>,
        path_prefix: impl Into<String>,
    ) -> Self {
        Self {
            scheme: scheme.into(),
            method: method.into(),
            host_port: host_port.into(),
            path_prefix: path_prefix.into(),
            max_request_bytes: None,
            content_type: None,
        }
    }

    /// Sets an optional maximum request body size in bytes for this route.
    pub fn with_max_request_bytes(mut self, max_request_bytes: usize) -> Self {
        self.max_request_bytes = Some(max_request_bytes);
        self
    }

    /// Sets an explicit outbound `Content-Type` header for POST requests matching this route.
    pub fn with_content_type(mut self, content_type: impl Into<String>) -> Self {
        self.content_type = Some(content_type.into());
        self
    }
}

/// Zero-Secret Host Credential Broker binding.
///
/// Injects `<header_name>: <value_prefix><env_val>\r\n` strictly on outbound requests matching
/// `(scheme, host_port, path_prefix)` without exposing resolved secret values to guest memory,
/// response structs, errors, or debug logs.
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SecretHeaderBinding {
    /// Required lowercase URL scheme (`"http"` or `"https"`).
    pub scheme: String,
    /// Exact target `host:port` (or `host`, which normalizes with default port `80` / `443`).
    pub host_port: String,
    /// Clean `/`-boundary URL path prefix (e.g. `"/v1/refunds"`).
    pub path_prefix: String,
    /// HTTP header name to inject (e.g. `"Authorization"`, `"X-API-Key"`).
    pub header_name: String,
    /// Host environment variable name containing the secret token (e.g. `"STRIPE_API_KEY"`).
    pub env_var: String,
    /// Optional prefix prepended to the environment variable value (e.g. `"Bearer "`).
    #[serde(default)]
    pub value_prefix: String,
}

impl fmt::Debug for SecretHeaderBinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretHeaderBinding")
            .field("scheme", &self.scheme)
            .field("host_port", &self.host_port)
            .field("path_prefix", &self.path_prefix)
            .field("header_name", &self.header_name)
            .field("env_var", &self.env_var)
            .field(
                "value_prefix",
                if self.value_prefix.is_empty() {
                    &""
                } else {
                    &"<redacted>"
                },
            )
            .finish()
    }
}

impl SecretHeaderBinding {
    /// Constructs a new Zero-Secret Host Credential Broker binding.
    pub fn new(
        scheme: impl Into<String>,
        host_port: impl Into<String>,
        path_prefix: impl Into<String>,
        header_name: impl Into<String>,
        env_var: impl Into<String>,
        value_prefix: impl Into<String>,
    ) -> Self {
        Self {
            scheme: scheme.into(),
            host_port: host_port.into(),
            path_prefix: path_prefix.into(),
            header_name: header_name.into(),
            env_var: env_var.into(),
            value_prefix: value_prefix.into(),
        }
    }
}

/// Fail-closed capability sandbox policy governing WASI 0.2 host I/O handlers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CapabilitySandboxPolicy {
    /// Allowed filesystem jail root directories (empty = deny all FS access).
    pub allow_dirs: Vec<PathBuf>,
    /// Exact allowlisted outbound HTTP `host:port` pairs (empty = default-deny all HTTP).
    pub allow_hosts: BTreeSet<String>,
    /// Fine-grained outbound HTTP/HTTPS route allowlist. When non-empty, EVERY outbound request
    /// and EVERY `3xx` redirect target MUST match an entry here (superseding coarse `allow_hosts`).
    #[serde(default)]
    pub allow_routes: Vec<AllowedHttpRoute>,
    /// When `true`, blocks DNS resolutions and literal IPs targeting private, loopback,
    /// link-local/metadata, CGNAT, unspecified, multicast, or IPv4-mapped private IP ranges.
    #[serde(default)]
    pub block_private_ips: bool,
    /// Zero-Secret Host Credential Broker bindings injected strictly on matching outbound routes.
    #[serde(default)]
    pub secret_bindings: Vec<SecretHeaderBinding>,
    /// Optional custom PEM-encoded CA certificate bundle trusted alongside `webpki-roots` for
    /// TLS 1.3 verification (e.g. deterministic local HTTPS tests or private enterprise CAs).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub custom_ca_pem: Option<Vec<u8>>,
    /// Verified capabilities granted by the TCB-checked `HumanTrustManifest`.
    pub manifest_allowed_capabilities: BTreeSet<String>,
    /// Maximum readable/writable file size in bytes (hard-clamped `<= 16 MiB`).
    pub max_file_bytes: usize,
    /// Maximum end-to-end HTTP request timeout in ms (hard-clamped `1..=10_000`).
    pub http_timeout_ms: u64,
    /// Maximum HTTP response payload size in bytes (hard-clamped `<= 4 MiB`).
    pub max_http_response_bytes: usize,
    /// Maximum number of allowlisted `3xx` redirects to follow (`<= 10`).
    pub max_http_redirects: usize,
    /// Maximum total bytes captured in stdout buffer.
    pub max_stdio_bytes: usize,
    /// Maximum number of outbound HTTP requests permitted per invocation (`AG-22`).
    #[serde(default = "default_max_http_requests")]
    pub max_http_requests: usize,
    /// Maximum number of filesystem read/write operations permitted per invocation (`AG-22`).
    #[serde(default = "default_max_fs_ops")]
    pub max_fs_ops: usize,
    /// Maximum cumulative bytes written via `fs_write_str` per invocation (`AG-22`).
    #[serde(default = "default_max_total_written_bytes")]
    pub max_total_written_bytes: usize,
    /// Optional deterministic clock start timestamp (ms) for reproducible tests.
    pub deterministic_clock_start_ms: Option<u64>,
    /// Increment per call (ms) when `deterministic_clock_start_ms` is `Some(_)`.
    pub deterministic_clock_step_ms: u64,
}

impl Default for CapabilitySandboxPolicy {
    fn default() -> Self {
        Self {
            allow_dirs: Vec::new(),
            allow_hosts: BTreeSet::new(),
            allow_routes: Vec::new(),
            block_private_ips: false,
            secret_bindings: Vec::new(),
            custom_ca_pem: None,
            manifest_allowed_capabilities: BTreeSet::new(),
            max_file_bytes: DEFAULT_MAX_FILE_BYTES,
            http_timeout_ms: DEFAULT_HTTP_TIMEOUT_MS,
            max_http_response_bytes: DEFAULT_MAX_HTTP_RESPONSE_BYTES,
            max_http_redirects: DEFAULT_MAX_HTTP_REDIRECTS,
            max_stdio_bytes: DEFAULT_MAX_STDIO_BYTES,
            max_http_requests: DEFAULT_MAX_HTTP_REQUESTS,
            max_fs_ops: DEFAULT_MAX_FS_OPS,
            max_total_written_bytes: DEFAULT_MAX_TOTAL_WRITTEN_BYTES,
            deterministic_clock_start_ms: None,
            deterministic_clock_step_ms: 1,
        }
    }
}

impl CapabilitySandboxPolicy {
    /// Returns a completely locked-down default-deny policy (`0` dirs, `0` hosts, `0` caps).
    pub fn deny_all() -> Self {
        Self::default()
    }

    /// Returns a production-hardened default-deny policy with `block_private_ips = true`.
    pub fn production_deny_all() -> Self {
        Self {
            block_private_ips: true,
            ..Self::default()
        }
    }

    /// Creates a policy populated with capabilities from an already-verified `HumanTrustManifest`.
    pub fn from_verified_manifest(manifest: &axiom_tcb::HumanTrustManifest) -> Self {
        let caps = manifest
            .allowed_capabilities
            .iter()
            .map(|c| c.trim().to_string())
            .filter(|c| !c.is_empty())
            .collect();
        Self {
            manifest_allowed_capabilities: caps,
            ..Self::default()
        }
    }

    /// Verifies a Tier 1–3 certificate bundle via frozen `axiom_tcb::verify_bundle` BEFORE
    /// extracting its granted capabilities. Fails closed if signature, hash, gas, LF proof,
    /// or capability subset checks fail.
    pub fn from_verified_bundle_json(bundle_json: &str) -> Result<Self, FfiError> {
        let report = axiom_tcb::verify_bundle(bundle_json).map_err(|e| {
            FfiError::UntrustedModuleCertificate(format!(
                "Capability policy rejected untrusted TCB bundle: {e}"
            ))
        })?;
        if report.status != "VERIFIED" {
            return Err(FfiError::UntrustedModuleCertificate(format!(
                "Capability policy rejected non-verified TCB status '{}'",
                report.status
            )));
        }
        let bundle: axiom_tcb::CertificateBundle = serde_json::from_str(bundle_json)
            .map_err(|e| FfiError::SerializationError(format!("Invalid bundle JSON: {e}")))?;
        Ok(Self::from_verified_manifest(&bundle.manifest))
    }

    /// Adds a directory to the filesystem jail allowlist.
    pub fn with_allow_dir(mut self, dir: impl Into<PathBuf>) -> Self {
        self.allow_dirs.push(dir.into());
        self
    }

    /// Adds multiple directories to the filesystem jail allowlist.
    pub fn with_allow_dirs<I, P>(mut self, dirs: I) -> Self
    where
        I: IntoIterator<Item = P>,
        P: Into<PathBuf>,
    {
        for dir in dirs {
            self.allow_dirs.push(dir.into());
        }
        self
    }

    /// Adds an exact `host:port` entry (normalized lowercase) to `allow_hosts`.
    pub fn with_allow_host(mut self, host_port: impl Into<String>) -> Self {
        let norm = normalize_allow_host(&host_port.into());
        if !norm.is_empty() {
            self.allow_hosts.insert(norm);
        }
        self
    }

    /// Adds multiple `host:port` entries to `allow_hosts`.
    pub fn with_allow_hosts<I, S>(mut self, hosts: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        for host in hosts {
            let norm = normalize_allow_host(&host.into());
            if !norm.is_empty() {
                self.allow_hosts.insert(norm);
            }
        }
        self
    }

    /// Adds a fine-grained outbound HTTP/HTTPS route allowlist entry.
    pub fn with_allow_route(mut self, route: AllowedHttpRoute) -> Self {
        self.allow_routes.push(route);
        self
    }

    /// Adds multiple fine-grained outbound HTTP/HTTPS route allowlist entries.
    pub fn with_allow_routes<I>(mut self, routes: I) -> Self
    where
        I: IntoIterator<Item = AllowedHttpRoute>,
    {
        self.allow_routes.extend(routes);
        self
    }

    /// Configures whether private/internal/loopback/metadata IPs are blocked on outbound HTTP/HTTPS.
    pub fn with_block_private_ips(mut self, block: bool) -> Self {
        self.block_private_ips = block;
        self
    }

    /// Adds a Zero-Secret Host Credential Broker header binding.
    pub fn with_secret_binding(mut self, binding: SecretHeaderBinding) -> Self {
        self.secret_bindings.push(binding);
        self
    }

    /// Adds multiple Zero-Secret Host Credential Broker header bindings.
    pub fn with_secret_bindings<I>(mut self, bindings: I) -> Self
    where
        I: IntoIterator<Item = SecretHeaderBinding>,
    {
        self.secret_bindings.extend(bindings);
        self
    }

    /// Configures a custom PEM-encoded CA certificate bundle for TLS 1.3 verification.
    pub fn with_custom_ca_pem(mut self, pem: Vec<u8>) -> Self {
        self.custom_ca_pem = Some(pem);
        self
    }

    /// Grants a single manifest capability (e.g. `"fs.read"`, `"net.http"`, `"io"`, `"clock"`).
    pub fn with_capability(mut self, cap: impl Into<String>) -> Self {
        let trimmed = cap.into().trim().to_string();
        if !trimmed.is_empty() {
            self.manifest_allowed_capabilities.insert(trimmed);
        }
        self
    }

    /// Grants multiple manifest capabilities.
    pub fn with_capabilities<I, S>(mut self, caps: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        for cap in caps {
            let trimmed = cap.into().trim().to_string();
            if !trimmed.is_empty() {
                self.manifest_allowed_capabilities.insert(trimmed);
            }
        }
        self
    }

    /// Configures `max_file_bytes` clamped to `<= HARD_MAX_FILE_BYTES` (`16 MiB`).
    pub fn with_max_file_bytes(mut self, bytes: usize) -> Self {
        self.max_file_bytes = bytes.min(HARD_MAX_FILE_BYTES);
        self
    }

    /// Configures `http_timeout_ms` clamped to `1..=HARD_MAX_HTTP_TIMEOUT_MS` (`10 s`).
    pub fn with_http_timeout_ms(mut self, ms: u64) -> Self {
        self.http_timeout_ms = ms.clamp(1, HARD_MAX_HTTP_TIMEOUT_MS);
        self
    }

    /// Configures `max_http_response_bytes` clamped to `<= HARD_MAX_HTTP_RESPONSE_BYTES` (`4 MiB`).
    pub fn with_max_http_response_bytes(mut self, bytes: usize) -> Self {
        self.max_http_response_bytes = bytes.min(HARD_MAX_HTTP_RESPONSE_BYTES);
        self
    }

    /// Configures `max_http_redirects` clamped to `<= 10`.
    pub fn with_max_http_redirects(mut self, max: usize) -> Self {
        self.max_http_redirects = max.min(HARD_MAX_HTTP_REDIRECTS);
        self
    }

    /// Configures `max_stdio_bytes`.
    pub fn with_max_stdio_bytes(mut self, bytes: usize) -> Self {
        self.max_stdio_bytes = bytes;
        self
    }

    /// Configures maximum outbound HTTP requests per invocation (`AG-22`).
    pub fn with_max_http_requests(mut self, max: usize) -> Self {
        self.max_http_requests = max;
        self
    }

    /// Configures maximum filesystem operations per invocation (`AG-22`).
    pub fn with_max_fs_ops(mut self, max: usize) -> Self {
        self.max_fs_ops = max;
        self
    }

    /// Configures maximum cumulative written bytes per invocation (`AG-22`).
    pub fn with_max_total_written_bytes(mut self, bytes: usize) -> Self {
        self.max_total_written_bytes = bytes;
        self
    }

    /// Configures a deterministic monotonic clock starting at `start_ms` and advancing by `step_ms`.
    pub fn with_deterministic_clock(mut self, start_ms: u64, step_ms: u64) -> Self {
        self.deterministic_clock_start_ms = Some(start_ms);
        self.deterministic_clock_step_ms = step_ms;
        self
    }

    /// Effective file byte cap (`<= 16 MiB`).
    pub fn effective_max_file_bytes(&self) -> usize {
        self.max_file_bytes.min(HARD_MAX_FILE_BYTES)
    }

    /// Effective HTTP deadline (`1 ms ..= 10 s`).
    pub fn effective_http_timeout(&self) -> Duration {
        Duration::from_millis(self.http_timeout_ms.clamp(1, HARD_MAX_HTTP_TIMEOUT_MS))
    }

    /// Effective HTTP response byte cap (`<= 4 MiB`).
    pub fn effective_max_http_response_bytes(&self) -> usize {
        self.max_http_response_bytes
            .min(HARD_MAX_HTTP_RESPONSE_BYTES)
    }

    /// Effective redirect hop ceiling (`<= 10`).
    pub fn effective_max_http_redirects(&self) -> usize {
        self.max_http_redirects.min(HARD_MAX_HTTP_REDIRECTS)
    }

    /// Returns `true` if `capability` is granted in `manifest_allowed_capabilities`.
    pub fn is_capability_allowed(&self, capability: &str) -> bool {
        self.manifest_allowed_capabilities.contains(capability)
    }

    /// Enforces that `capability` is present in `manifest_allowed_capabilities`.
    pub fn require_capability(&self, capability: &str) -> Result<(), SandboxPolicyError> {
        if self.is_capability_allowed(capability) {
            Ok(())
        } else {
            Err(SandboxPolicyError::UnauthorizedCapability {
                capability: capability.to_string(),
            })
        }
    }

    /// Returns `true` iff `canonical_host_port` (`host:port`) is explicitly allowlisted.
    pub fn is_host_allowed(&self, canonical_host_port: &str) -> bool {
        let needle = normalize_allow_host(canonical_host_port);
        if needle.is_empty() || needle.contains('*') {
            return false;
        }
        self.allow_hosts
            .iter()
            .any(|entry| normalize_allow_host(entry) == needle)
    }

    /// Returns the first `AllowedHttpRoute` matching `(scheme, method, canonical_host_port,
    /// path_and_query, request_body_len)`, enforcing exact lowercase `scheme`, case-insensitive
    /// `method` or `"*"`, exact normalized `host_port`, clean `/`-boundary `path_prefix` with
    /// traversal defense, and `body_len <= max_request_bytes` if set.
    pub fn matching_route(
        &self,
        scheme: &str,
        method: &str,
        canonical_host_port: &str,
        path_and_query: &str,
        request_body_len: usize,
    ) -> Option<&AllowedHttpRoute> {
        let req_scheme = scheme.trim().to_ascii_lowercase();
        if req_scheme != "http" && req_scheme != "https" {
            return None;
        }
        let req_host_port = normalize_host_port_for_scheme(canonical_host_port, &req_scheme);
        if req_host_port.is_empty() {
            return None;
        }
        let req_method = method.trim();
        if req_method.is_empty() {
            return None;
        }
        self.allow_routes.iter().find(|route| {
            let r_scheme = route.scheme.trim().to_ascii_lowercase();
            if r_scheme != req_scheme {
                return false;
            }
            let r_method = route.method.trim();
            if r_method.is_empty() || (r_method != "*" && !r_method.eq_ignore_ascii_case(req_method))
            {
                return false;
            }
            let r_host_port = normalize_host_port_for_scheme(&route.host_port, &r_scheme);
            if r_host_port.is_empty() || r_host_port != req_host_port {
                return false;
            }
            if !path_matches_prefix(path_and_query, &route.path_prefix) {
                return false;
            }
            if let Some(max_req) = route.max_request_bytes {
                if request_body_len > max_req {
                    return false;
                }
            }
            true
        })
    }

    /// Returns `true` iff the given `(scheme, method, canonical_host_port, path_and_query, body_len)`
    /// matches at least one entry in `allow_routes`.
    pub fn is_route_allowed(
        &self,
        scheme: &str,
        method: &str,
        canonical_host_port: &str,
        path_and_query: &str,
        request_body_len: usize,
    ) -> bool {
        self.matching_route(
            scheme,
            method,
            canonical_host_port,
            path_and_query,
            request_body_len,
        )
        .is_some()
    }
}

fn normalize_allow_host(raw: &str) -> String {
    let trimmed = raw.trim().to_ascii_lowercase();
    if trimmed.is_empty() || trimmed.contains('*') {
        return String::new();
    }
    trimmed
}

fn normalize_host_port_for_scheme(raw: &str, scheme: &str) -> String {
    let default_port: u16 = match scheme {
        "http" => 80,
        "https" => 443,
        _ => return String::new(),
    };
    let trimmed = raw.trim().to_ascii_lowercase();
    if trimmed.is_empty()
        || trimmed.contains('*')
        || trimmed.contains('@')
        || trimmed.contains('/')
        || trimmed.contains('\\')
        || trimmed.bytes().any(|b| b < 0x21 || b == 0x7F)
    {
        return String::new();
    }
    if let Some(after_bracket) = trimmed.strip_prefix('[') {
        let Some(close_idx) = after_bracket.find(']') else {
            return String::new();
        };
        let ipv6_host = &after_bracket[..close_idx];
        if ipv6_host.is_empty() {
            return String::new();
        }
        let port_tail = &after_bracket[close_idx + 1..];
        let port = if port_tail.is_empty() {
            default_port
        } else if let Some(p_str) = port_tail.strip_prefix(':') {
            match p_str.parse::<u16>() {
                Ok(p) if p > 0 => p,
                _ => return String::new(),
            }
        } else {
            return String::new();
        };
        format!("[{ipv6_host}]:{port}")
    } else {
        let mut parts = trimmed.split(':');
        let host = parts.next().unwrap_or("");
        let port_opt = parts.next();
        if parts.next().is_some() || host.is_empty() {
            return String::new();
        }
        let port = match port_opt {
            None => default_port,
            Some(p_str) => match p_str.parse::<u16>() {
                Ok(p) if p > 0 => p,
                _ => return String::new(),
            },
        };
        format!("{host}:{port}")
    }
}

/// Stateful, `#![forbid(unsafe_code)]` WASI 0.2 host handler governed by `CapabilitySandboxPolicy`.
#[derive(Clone)]
pub struct WasiCapabilityHost {
    policy: CapabilitySandboxPolicy,
    stdout_lines: Vec<String>,
    stdout_bytes: usize,
    stdin_lines: VecDeque<String>,
    started_at: Instant,
    base_epoch_ms: u64,
    last_clock_ms: u64,
    deterministic_calls: u64,
    last_error: Option<SandboxPolicyError>,
    applied_secret_bindings: Vec<String>,
    tracked_secrets: Vec<Zeroizing<String>>,
    http_requests_made: usize,
    fs_ops_made: usize,
    total_written_bytes: usize,
}

impl fmt::Debug for WasiCapabilityHost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasiCapabilityHost")
            .field("policy", &self.policy)
            .field("stdout_lines", &self.stdout_lines)
            .field("stdout_bytes", &self.stdout_bytes)
            .field("stdin_lines_len", &self.stdin_lines.len())
            .field("last_clock_ms", &self.last_clock_ms)
            .field("last_error", &self.last_error)
            .field("applied_secret_bindings", &self.applied_secret_bindings)
            .field("tracked_secrets_count", &self.tracked_secrets.len())
            .field("http_requests_made", &self.http_requests_made)
            .field("fs_ops_made", &self.fs_ops_made)
            .field("total_written_bytes", &self.total_written_bytes)
            .finish()
    }
}

impl Default for WasiCapabilityHost {
    fn default() -> Self {
        Self::new(CapabilitySandboxPolicy::deny_all())
    }
}

impl WasiCapabilityHost {
    /// Creates a new capability-gated WASI 0.2 host enforcing `policy`.
    pub fn new(policy: CapabilitySandboxPolicy) -> Self {
        let base_epoch_ms = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_millis() as u64)
            .unwrap_or(0);
        let initial_clock = policy.deterministic_clock_start_ms.unwrap_or(base_epoch_ms);
        Self {
            policy,
            stdout_lines: Vec::new(),
            stdout_bytes: 0,
            stdin_lines: VecDeque::new(),
            started_at: Instant::now(),
            base_epoch_ms,
            last_clock_ms: initial_clock,
            deterministic_calls: 0,
            last_error: None,
            applied_secret_bindings: Vec::new(),
            tracked_secrets: Vec::new(),
            http_requests_made: 0,
            fs_ops_made: 0,
            total_written_bytes: 0,
        }
    }

    /// Resets per-invocation host I/O counters (`http_requests_made`, `fs_ops_made`, `total_written_bytes`).
    pub fn reset_invocation_counters(&mut self) {
        self.http_requests_made = 0;
        self.fs_ops_made = 0;
        self.total_written_bytes = 0;
    }

    /// Scrubs any exact, URL-encoded, or Base64 echoes of resolved `secret_bindings` values from `text`.
    pub fn scrub_secrets(&self, text: &str) -> String {
        scrub_text_with_secrets(text, &self.tracked_secrets)
    }

    fn scrub_error(&self, err: SandboxPolicyError) -> SandboxPolicyError {
        if self.tracked_secrets.is_empty() {
            return err;
        }
        match err {
            SandboxPolicyError::HttpStatusError { status, body } => {
                SandboxPolicyError::HttpStatusError {
                    status,
                    body: self.scrub_secrets(&body),
                }
            }
            SandboxPolicyError::HttpTransportError { message } => {
                SandboxPolicyError::HttpTransportError {
                    message: self.scrub_secrets(&message),
                }
            }
            SandboxPolicyError::InvalidUrl { url, reason } => SandboxPolicyError::InvalidUrl {
                url: self.scrub_secrets(&url),
                reason: self.scrub_secrets(&reason),
            },
            SandboxPolicyError::RedirectHostNotAllowed {
                from_host,
                target_host,
                location,
            } => SandboxPolicyError::RedirectHostNotAllowed {
                from_host: self.scrub_secrets(&from_host),
                target_host: self.scrub_secrets(&target_host),
                location: self.scrub_secrets(&location),
            },
            SandboxPolicyError::RouteNotAllowed { method, url } => {
                SandboxPolicyError::RouteNotAllowed {
                    method,
                    url: self.scrub_secrets(&url),
                }
            }
            SandboxPolicyError::FsIoError { path, message } => SandboxPolicyError::FsIoError {
                path: self.scrub_secrets(&path),
                message: self.scrub_secrets(&message),
            },
            SandboxPolicyError::PathEscape { path, reason } => SandboxPolicyError::PathEscape {
                path: self.scrub_secrets(&path),
                reason: self.scrub_secrets(&reason),
            },
            other => other,
        }
    }

    /// Returns a shared reference to the governing `CapabilitySandboxPolicy`.
    pub fn policy(&self) -> &CapabilitySandboxPolicy {
        &self.policy
    }

    /// Updates the governing policy (resets deterministic counter if clock mode changes).
    pub fn set_policy(&mut self, policy: CapabilitySandboxPolicy) {
        if let Some(start) = policy.deterministic_clock_start_ms {
            self.last_clock_ms = start;
            self.deterministic_calls = 0;
        }
        self.policy = policy;
    }

    /// Queues a single line for subsequent `io_read_line()` calls.
    pub fn push_stdin_line(&mut self, line: impl Into<String>) {
        self.stdin_lines.push_back(line.into());
    }

    /// Queues multiple lines for subsequent `io_read_line()` calls.
    pub fn extend_stdin_lines<I, S>(&mut self, lines: I)
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        for line in lines {
            self.stdin_lines.push_back(line.into());
        }
    }

    /// Returns all captured `io_print` messages in call order.
    pub fn captured_stdout(&self) -> &[String] {
        &self.stdout_lines
    }

    /// Drains and returns all captured `io_print` messages.
    pub fn take_captured_stdout(&mut self) -> Vec<String> {
        self.stdout_bytes = 0;
        std::mem::take(&mut self.stdout_lines)
    }

    /// Returns the most recent policy error recorded on this host, if any.
    pub fn last_error(&self) -> Option<&SandboxPolicyError> {
        self.last_error.as_ref()
    }

    /// Clears the recorded last policy error.
    pub fn clear_last_error(&mut self) {
        self.last_error = None;
    }

    /// Returns safe audit labels (`"<HeaderName> via env:<ENV_VAR>"`) recording which host-side
    /// secret bindings were injected onto outbound HTTP/HTTPS requests. Secret values are NEVER
    /// stored or exposed here.
    pub fn audit_secret_bindings_applied(&self) -> &[String] {
        &self.applied_secret_bindings
    }

    fn record_result<T>(
        &mut self,
        res: Result<T, SandboxPolicyError>,
    ) -> Result<T, SandboxPolicyError> {
        match res {
            Ok(v) => {
                self.last_error = None;
                Ok(v)
            }
            Err(e) => {
                let scrubbed = self.scrub_error(e);
                self.last_error = Some(scrubbed.clone());
                Err(scrubbed)
            }
        }
    }

    /// Capability-gated jailed UTF-8 file read (`Cap<"fs.read">`).
    pub fn fs_read_str(&mut self, path: &str) -> Result<String, SandboxPolicyError> {
        let res = self.fs_read_str_inner(path);
        self.record_result(res)
    }

    fn fs_read_str_inner(&mut self, path: &str) -> Result<String, SandboxPolicyError> {
        self.policy.require_capability(CAP_FS_READ)?;
        if self.fs_ops_made >= self.policy.max_fs_ops {
            return Err(SandboxPolicyError::FsIoError {
                path: path.to_string(),
                message: format!(
                    "filesystem operation cap ({}) exceeded",
                    self.policy.max_fs_ops
                ),
            });
        }
        self.fs_ops_made = self.fs_ops_made.saturating_add(1);

        let (canon_root, target) = resolve_jailed_path(&self.policy.allow_dirs, path, false)?;
        let max_bytes = self.policy.effective_max_file_bytes();

        let file = open_jailed_read_nofollow(&target, path)?;
        let meta = file.metadata().map_err(|e| SandboxPolicyError::FsIoError {
            path: path.to_string(),
            message: e.to_string(),
        })?;
        if is_symlink_or_reparse_point(&meta) {
            return Err(SandboxPolicyError::PathEscape {
                path: path.to_string(),
                reason: "target is a symlink or NTFS reparse point".into(),
            });
        }
        if meta.is_dir() {
            return Err(SandboxPolicyError::FsIoError {
                path: path.to_string(),
                message: "target path is a directory".into(),
            });
        }
        let canon_target = fs::canonicalize(&target).map_err(|e| SandboxPolicyError::FsIoError {
            path: path.to_string(),
            message: e.to_string(),
        })?;
        if !canon_target.starts_with(&canon_root) {
            return Err(SandboxPolicyError::PathEscape {
                path: path.to_string(),
                reason: "opened file escaped allowed jail directory".into(),
            });
        }
        if meta.len() > max_bytes as u64 {
            return Err(SandboxPolicyError::FileTooLarge {
                bytes: usize::try_from(meta.len()).unwrap_or(usize::MAX),
                max_bytes,
            });
        }

        let cap_hint = usize::try_from(meta.len()).unwrap_or(0).min(max_bytes);
        let mut buf = Vec::with_capacity(cap_hint);
        let mut limited = file.take((max_bytes as u64).saturating_add(1));
        limited
            .read_to_end(&mut buf)
            .map_err(|e| SandboxPolicyError::FsIoError {
                path: path.to_string(),
                message: e.to_string(),
            })?;
        if buf.len() > max_bytes {
            return Err(SandboxPolicyError::FileTooLarge {
                bytes: buf.len(),
                max_bytes,
            });
        }

        String::from_utf8(buf).map_err(|_| SandboxPolicyError::InvalidUtf8 {
            context: format!("fs_read_str('{path}')"),
        })
    }

    /// Capability-gated jailed UTF-8 file write (`Cap<"fs.write">`). Returns bytes written.
    pub fn fs_write_str(&mut self, path: &str, data: &str) -> Result<u64, SandboxPolicyError> {
        let res = self.fs_write_str_inner(path, data);
        self.record_result(res)
    }

    fn fs_write_str_inner(&mut self, path: &str, data: &str) -> Result<u64, SandboxPolicyError> {
        self.policy.require_capability(CAP_FS_WRITE)?;
        if self.fs_ops_made >= self.policy.max_fs_ops {
            return Err(SandboxPolicyError::FsIoError {
                path: path.to_string(),
                message: format!(
                    "filesystem operation cap ({}) exceeded",
                    self.policy.max_fs_ops
                ),
            });
        }
        let max_bytes = self.policy.effective_max_file_bytes();
        if data.len() > max_bytes {
            return Err(SandboxPolicyError::FileTooLarge {
                bytes: data.len(),
                max_bytes,
            });
        }
        let next_total_written = self.total_written_bytes.saturating_add(data.len());
        if next_total_written > self.policy.max_total_written_bytes {
            return Err(SandboxPolicyError::FileTooLarge {
                bytes: next_total_written,
                max_bytes: self.policy.max_total_written_bytes,
            });
        }
        self.fs_ops_made = self.fs_ops_made.saturating_add(1);

        let (canon_root, rel_components) =
            resolve_jailed_components(&self.policy.allow_dirs, path)?;
        let parent_dir = ensure_jailed_parent_dirs(
            &canon_root,
            &rel_components[..rel_components.len() - 1],
            path,
        )?;
        let file_name = &rel_components[rel_components.len() - 1];
        let target = parent_dir.join(file_name);

        if let Ok(meta) = fs::symlink_metadata(&target) {
            if is_symlink_or_reparse_point(&meta) {
                return Err(SandboxPolicyError::PathEscape {
                    path: path.to_string(),
                    reason: "target symlink or NTFS junction is forbidden".into(),
                });
            }
            if meta.is_dir() {
                return Err(SandboxPolicyError::FsIoError {
                    path: path.to_string(),
                    message: "cannot overwrite a directory".into(),
                });
            }
        }

        let mut file = open_jailed_write_nofollow(&target, path)?;
        let opened_meta = file.metadata().map_err(|e| SandboxPolicyError::FsIoError {
            path: path.to_string(),
            message: e.to_string(),
        })?;
        if is_symlink_or_reparse_point(&opened_meta) {
            return Err(SandboxPolicyError::PathEscape {
                path: path.to_string(),
                reason: "opened write target is a symlink or NTFS reparse point".into(),
            });
        }
        if opened_meta.is_dir() {
            return Err(SandboxPolicyError::FsIoError {
                path: path.to_string(),
                message: "cannot overwrite a directory".into(),
            });
        }
        let canon_target = fs::canonicalize(&target).map_err(|_| SandboxPolicyError::PathEscape {
            path: path.to_string(),
            reason: "write target cannot be canonicalized inside jail".into(),
        })?;
        if !canon_target.starts_with(&canon_root) {
            return Err(SandboxPolicyError::PathEscape {
                path: path.to_string(),
                reason: "write target escaped jail root".into(),
            });
        }

        file.set_len(0).map_err(|e| SandboxPolicyError::FsIoError {
            path: path.to_string(),
            message: e.to_string(),
        })?;
        file.write_all(data.as_bytes())
            .map_err(|e| SandboxPolicyError::FsIoError {
                path: path.to_string(),
                message: e.to_string(),
            })?;
        file.flush().map_err(|e| SandboxPolicyError::FsIoError {
            path: path.to_string(),
            message: e.to_string(),
        })?;

        self.total_written_bytes = next_total_written;
        Ok(data.len() as u64)
    }

    /// Capability-gated allowlisted HTTP GET (`Cap<"net.http">`) returning full `HttpResponse`.
    pub fn http_get_response(&mut self, url: &str) -> Result<HttpResponse, SandboxPolicyError> {
        let res = self.http_request_inner("GET", url, None, "");
        self.record_result(res)
    }

    /// Capability-gated allowlisted HTTP POST (`Cap<"net.http">`) returning full `HttpResponse`.
    pub fn http_post_response(
        &mut self,
        url: &str,
        body: &str,
    ) -> Result<HttpResponse, SandboxPolicyError> {
        let res = self.http_request_inner("POST", url, Some("application/json"), body);
        self.record_result(res)
    }

    /// Capability-gated allowlisted HTTP GET (`Cap<"net.http">`) returning UTF-8 body for `2xx`.
    pub fn http_get(&mut self, url: &str) -> Result<String, SandboxPolicyError> {
        let resp = self.http_get_response(url)?;
        if (200..300).contains(&resp.status) {
            Ok(resp.body)
        } else {
            let err = SandboxPolicyError::HttpStatusError {
                status: resp.status,
                body: resp.body,
            };
            self.last_error = Some(err.clone());
            Err(err)
        }
    }

    /// Capability-gated allowlisted HTTP POST (`Cap<"net.http">`) returning UTF-8 body for `2xx`.
    pub fn http_post(&mut self, url: &str, body: &str) -> Result<String, SandboxPolicyError> {
        let resp = self.http_post_response(url, body)?;
        if (200..300).contains(&resp.status) {
            Ok(resp.body)
        } else {
            let err = SandboxPolicyError::HttpStatusError {
                status: resp.status,
                body: resp.body,
            };
            self.last_error = Some(err.clone());
            Err(err)
        }
    }

    fn http_request_inner(
        &mut self,
        initial_method: &str,
        initial_url: &str,
        initial_content_type: Option<&str>,
        initial_body: &str,
    ) -> Result<HttpResponse, SandboxPolicyError> {
        self.policy.require_capability(CAP_NET_HTTP)?;
        if self.http_requests_made >= self.policy.max_http_requests {
            return Err(SandboxPolicyError::HttpTransportError {
                message: format!(
                    "outbound HTTP request cap ({}) exceeded",
                    self.policy.max_http_requests
                ),
            });
        }
        self.http_requests_made = self.http_requests_made.saturating_add(1);

        let max_bytes = self.policy.effective_max_http_response_bytes();
        if initial_body.len() > max_bytes {
            return Err(SandboxPolicyError::ResponseTooLarge {
                bytes: initial_body.len(),
                max_bytes,
            });
        }

        let mut current_url = parse_http_url(initial_url)?;
        let mut route_content_type: Option<String> = None;
        if !self.policy.allow_routes.is_empty() {
            let Some(matched) = self.policy.matching_route(
                &current_url.scheme,
                initial_method,
                &current_url.canonical_host_port,
                &current_url.path_and_query,
                initial_body.len(),
            ) else {
                return Err(SandboxPolicyError::RouteNotAllowed {
                    method: initial_method.to_string(),
                    url: current_url.canonical_url(),
                });
            };
            if let Some(ref ct) = matched.content_type {
                if ct.is_empty()
                    || ct.bytes().any(|b| b == b'\r' || b == b'\n' || b == 0 || b < 0x20 || b == 0x7F)
                {
                    return Err(SandboxPolicyError::HttpTransportError {
                        message: "Invalid Content-Type header configured on allow_routes entry".into(),
                    });
                }
                route_content_type = Some(ct.clone());
            }
        } else if !self.policy.is_host_allowed(&current_url.canonical_host_port) {
            return Err(SandboxPolicyError::HostNotAllowed {
                host_port: current_url.canonical_host_port,
            });
        }

        let timeout = self.policy.effective_http_timeout();
        let timeout_ms = timeout.as_millis() as u64;
        let deadline = Instant::now() + timeout;
        let max_redirects = self.policy.effective_max_http_redirects();

        let mut method = initial_method.to_string();
        let mut content_type = if initial_method.eq_ignore_ascii_case("POST") {
            route_content_type.or_else(|| initial_content_type.map(str::to_string))
        } else {
            initial_content_type.map(str::to_string)
        };
        let mut body = initial_body.to_string();
        let mut redirects_followed = 0usize;

        loop {
            let (status, mut headers, resp_body) = execute_single_http11_request(
                &self.policy,
                &current_url,
                &method,
                content_type.as_deref(),
                &body,
                deadline,
                timeout_ms,
                max_bytes,
                &mut self.applied_secret_bindings,
                &mut self.tracked_secrets,
            )?;

            let scrubbed_body = scrub_text_with_secrets(&resp_body, &self.tracked_secrets);
            if !self.tracked_secrets.is_empty() {
                for val in headers.values_mut() {
                    *val = scrub_text_with_secrets(val, &self.tracked_secrets);
                }
            }

            if matches!(status, 301..=303 | 307 | 308) {
                let location = headers
                    .get("location")
                    .cloned()
                    .ok_or_else(|| SandboxPolicyError::HttpTransportError {
                        message: format!("HTTP {status} redirect missing Location header"),
                    })?;

                let next_url = resolve_redirect_url(&current_url, &location)?;
                let downgrade_post_to_get = matches!(status, 301..=303) && method == "POST";
                let next_method = if downgrade_post_to_get {
                    "GET"
                } else {
                    method.as_str()
                };
                let next_body_len = if downgrade_post_to_get { 0 } else { body.len() };

                if !self.policy.allow_routes.is_empty() {
                    if !self.policy.is_route_allowed(
                        &next_url.scheme,
                        next_method,
                        &next_url.canonical_host_port,
                        &next_url.path_and_query,
                        next_body_len,
                    ) {
                        return Err(SandboxPolicyError::RouteNotAllowed {
                            method: next_method.to_string(),
                            url: next_url.canonical_url(),
                        });
                    }
                } else if !self.policy.is_host_allowed(&next_url.canonical_host_port) {
                    return Err(SandboxPolicyError::RedirectHostNotAllowed {
                        from_host: current_url.canonical_host_port,
                        target_host: next_url.canonical_host_port,
                        location,
                    });
                }

                redirects_followed += 1;
                if redirects_followed > max_redirects {
                    return Err(SandboxPolicyError::TooManyRedirects { max_redirects });
                }

                if downgrade_post_to_get {
                    method = "GET".to_string();
                    content_type = None;
                    body.clear();
                }
                current_url = next_url;
                continue;
            }

            return Ok(HttpResponse {
                status,
                headers,
                body: scrubbed_body,
                final_host_port: current_url.canonical_host_port,
                redirects_followed,
            });
        }
    }

    /// Capability-gated buffered stdout print (`Cap<"io">`). Returns bytes written.
    pub fn io_print(&mut self, msg: &str) -> Result<u64, SandboxPolicyError> {
        let res = self.io_print_inner(msg);
        self.record_result(res)
    }

    fn io_print_inner(&mut self, msg: &str) -> Result<u64, SandboxPolicyError> {
        self.policy.require_capability(CAP_IO)?;
        let scrubbed = self.scrub_secrets(msg);
        let next_total = self.stdout_bytes.saturating_add(scrubbed.len());
        if next_total > self.policy.max_stdio_bytes {
            return Err(SandboxPolicyError::StdioBufferExceeded {
                max_bytes: self.policy.max_stdio_bytes,
            });
        }
        self.stdout_bytes = next_total;
        self.stdout_lines.push(scrubbed);
        Ok(msg.len() as u64)
    }

    /// Capability-gated buffered stdin line read (`Cap<"io">`).
    pub fn io_read_line(&mut self) -> Result<String, SandboxPolicyError> {
        let res = self.io_read_line_inner();
        self.record_result(res)
    }

    fn io_read_line_inner(&mut self) -> Result<String, SandboxPolicyError> {
        self.policy.require_capability(CAP_IO)?;
        self.stdin_lines
            .pop_front()
            .ok_or(SandboxPolicyError::StdinEof)
    }

    /// Capability-gated monotonic (or deterministic) millisecond clock (`Cap<"clock">`).
    pub fn clock_now_ms(&mut self) -> Result<u64, SandboxPolicyError> {
        let res = self.clock_now_ms_inner();
        self.record_result(res)
    }

    fn clock_now_ms_inner(&mut self) -> Result<u64, SandboxPolicyError> {
        self.policy.require_capability(CAP_CLOCK)?;
        if let Some(start_ms) = self.policy.deterministic_clock_start_ms {
            let step = self.policy.deterministic_clock_step_ms;
            let now = start_ms.saturating_add(self.deterministic_calls.saturating_mul(step));
            self.deterministic_calls = self.deterministic_calls.saturating_add(1);
            let monotonic = now.max(self.last_clock_ms);
            self.last_clock_ms = monotonic;
            Ok(monotonic)
        } else {
            let elapsed_ms = self.started_at.elapsed().as_millis() as u64;
            let candidate = self.base_epoch_ms.saturating_add(elapsed_ms);
            let monotonic = candidate.max(self.last_clock_ms);
            self.last_clock_ms = monotonic;
            Ok(monotonic)
        }
    }
}

#[cfg(windows)]
fn is_symlink_or_reparse_point(meta: &fs::Metadata) -> bool {
    use std::os::windows::fs::MetadataExt;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
    meta.file_type().is_symlink() || (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
}

#[cfg(not(windows))]
fn is_symlink_or_reparse_point(meta: &fs::Metadata) -> bool {
    meta.file_type().is_symlink()
}

#[cfg(windows)]
fn open_jailed_read_nofollow(target: &Path, raw_path: &str) -> Result<File, SandboxPolicyError> {
    use std::os::windows::fs::OpenOptionsExt;
    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
    OpenOptions::new()
        .read(true)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(target)
        .map_err(|e| SandboxPolicyError::FsIoError {
            path: raw_path.to_string(),
            message: e.to_string(),
        })
}

#[cfg(not(windows))]
fn open_jailed_read_nofollow(target: &Path, raw_path: &str) -> Result<File, SandboxPolicyError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if let Some(flag) = unix_o_nofollow_flag() {
            opts.custom_flags(flag);
        }
    }
    opts.open(target).map_err(|e| {
        if e.raw_os_error() == Some(40) || e.raw_os_error() == Some(62) {
            SandboxPolicyError::PathEscape {
                path: raw_path.to_string(),
                reason: "target is a symlink (O_NOFOLLOW rejected)".into(),
            }
        } else {
            SandboxPolicyError::FsIoError {
                path: raw_path.to_string(),
                message: e.to_string(),
            }
        }
    })
}

#[cfg(windows)]
fn open_jailed_write_nofollow(target: &Path, raw_path: &str) -> Result<File, SandboxPolicyError> {
    use std::os::windows::fs::OpenOptionsExt;
    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
    OpenOptions::new()
        .write(true)
        .create(true)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(target)
        .map_err(|e| SandboxPolicyError::FsIoError {
            path: raw_path.to_string(),
            message: e.to_string(),
        })
}

#[cfg(not(windows))]
fn open_jailed_write_nofollow(target: &Path, raw_path: &str) -> Result<File, SandboxPolicyError> {
    let mut opts = OpenOptions::new();
    opts.write(true).create(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if let Some(flag) = unix_o_nofollow_flag() {
            opts.custom_flags(flag);
        }
    }
    opts.open(target).map_err(|e| {
        if e.raw_os_error() == Some(40) || e.raw_os_error() == Some(62) {
            SandboxPolicyError::PathEscape {
                path: raw_path.to_string(),
                reason: "write target is a symlink (O_NOFOLLOW rejected)".into(),
            }
        } else {
            SandboxPolicyError::FsIoError {
                path: raw_path.to_string(),
                message: e.to_string(),
            }
        }
    })
}

#[cfg(unix)]
fn unix_o_nofollow_flag() -> Option<i32> {
    #[cfg(all(any(target_os = "linux", target_os = "android"), any(target_arch = "x86_64", target_arch = "x86")))]
    {
        Some(0x20000)
    }
    #[cfg(all(any(target_os = "linux", target_os = "android"), any(target_arch = "aarch64", target_arch = "arm")))]
    {
        Some(0x10000)
    }
    #[cfg(any(target_os = "macos", target_os = "ios", target_os = "freebsd", target_os = "openbsd", target_os = "netbsd"))]
    {
        Some(0x0100)
    }
    #[cfg(not(any(
        all(any(target_os = "linux", target_os = "android"), any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64", target_arch = "arm")),
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
    )))]
    {
        None
    }
}

fn is_windows_dos_device_name(seg: &str) -> bool {
    let stem = seg.split('.').next().unwrap_or(seg).trim_end_matches([' ', '.']);
    let upper = stem.to_ascii_uppercase();
    matches!(
        upper.as_str(),
        "CON"
            | "PRN"
            | "AUX"
            | "NUL"
            | "CONIN$"
            | "CONOUT$"
            | "COM1"
            | "COM2"
            | "COM3"
            | "COM4"
            | "COM5"
            | "COM6"
            | "COM7"
            | "COM8"
            | "COM9"
            | "LPT1"
            | "LPT2"
            | "LPT3"
            | "LPT4"
            | "LPT5"
            | "LPT6"
            | "LPT7"
            | "LPT8"
            | "LPT9"
    )
}

fn validate_raw_path_lexical(raw_path: &str) -> Result<(), SandboxPolicyError> {
    if raw_path.is_empty() || raw_path.trim().is_empty() {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "path must be non-empty".into(),
        });
    }
    if raw_path
        .bytes()
        .any(|b| b == 0 || b == b'\r' || b == b'\n')
    {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "control or NUL byte forbidden in path".into(),
        });
    }
    // AG-06: Reject ANY leading pair of `/` or `\` (`\\`, `//`, `/\`, `\/`) to prevent
    // Windows mixed-slash UNC / SMB / device-namespace path bypasses.
    let raw_bytes = raw_path.as_bytes();
    if raw_bytes.len() >= 2
        && matches!(raw_bytes[0], b'/' | b'\\')
        && matches!(raw_bytes[1], b'/' | b'\\')
    {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "UNC or double-slash device prefix paths are forbidden".into(),
        });
    }
    for seg in raw_path.split(['/', '\\']) {
        if seg == ".." {
            return Err(SandboxPolicyError::PathEscape {
                path: raw_path.to_string(),
                reason: "parent directory '..' traversal is forbidden".into(),
            });
        }
        if !seg.is_empty() && seg != "." {
            if seg.ends_with(' ') || seg.ends_with('.') {
                return Err(SandboxPolicyError::PathEscape {
                    path: raw_path.to_string(),
                    reason: "trailing dot or space in path segment is forbidden".into(),
                });
            }
            if is_windows_dos_device_name(seg) {
                return Err(SandboxPolicyError::PathEscape {
                    path: raw_path.to_string(),
                    reason: format!("reserved Windows DOS device filename '{seg}' is forbidden"),
                });
            }
        }
    }

    let path = Path::new(raw_path);
    let mut comps = path.components().peekable();
    while let Some(comp) = comps.next() {
        match comp {
            Component::ParentDir => {
                return Err(SandboxPolicyError::PathEscape {
                    path: raw_path.to_string(),
                    reason: "parent directory '..' traversal is forbidden".into(),
                });
            }
            Component::Prefix(prefix) => {
                // AG-06: Whitelist strictly standard drive-letter prefixes `Prefix::Disk(_)`,
                // rejecting UNC, Verbatim, VerbatimUNC, VerbatimDisk, and DeviceNS prefixes.
                if !matches!(prefix.kind(), Prefix::Disk(_)) {
                    return Err(SandboxPolicyError::PathEscape {
                        path: raw_path.to_string(),
                        reason: "non-disk Windows path prefix is forbidden".into(),
                    });
                }
                if !matches!(comps.peek(), Some(Component::RootDir)) {
                    return Err(SandboxPolicyError::PathEscape {
                        path: raw_path.to_string(),
                        reason: "drive-relative paths are forbidden".into(),
                    });
                }
            }
            Component::RootDir | Component::CurDir => {}
            Component::Normal(os) => {
                if let Some(s) = os.to_str() {
                    if s.contains(':') {
                        return Err(SandboxPolicyError::PathEscape {
                            path: raw_path.to_string(),
                            reason: "alternate data stream or colon syntax is forbidden".into(),
                        });
                    }
                    if s.ends_with(' ') || s.ends_with('.') {
                        return Err(SandboxPolicyError::PathEscape {
                            path: raw_path.to_string(),
                            reason: "trailing dot or space in path segment is forbidden".into(),
                        });
                    }
                    if is_windows_dos_device_name(s) {
                        return Err(SandboxPolicyError::PathEscape {
                            path: raw_path.to_string(),
                            reason: format!("reserved Windows DOS device filename '{s}' is forbidden"),
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

fn extract_disk_and_normals(path: &Path) -> Option<(Option<u8>, Vec<OsString>)> {
    let mut drive: Option<u8> = None;
    let mut normals = Vec::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => match p.kind() {
                Prefix::Disk(d) | Prefix::VerbatimDisk(d) => {
                    drive = Some(d.to_ascii_uppercase());
                }
                _ => return None,
            },
            Component::RootDir | Component::CurDir => {}
            Component::ParentDir => return None,
            Component::Normal(s) => normals.push(s.to_os_string()),
        }
    }
    Some((drive, normals))
}

fn os_segment_eq(a: &OsStr, b: &OsStr) -> bool {
    #[cfg(windows)]
    {
        match (a.to_str(), b.to_str()) {
            (Some(sa), Some(sb)) => sa.eq_ignore_ascii_case(sb),
            _ => a == b,
        }
    }
    #[cfg(not(windows))]
    {
        a == b
    }
}

/// Lexically strips an allowed jail root prefix from an absolute candidate path
/// BEFORE issuing any filesystem `exists()` or `canonicalize()` syscalls (`AG-06`).
fn lexical_strip_jail_prefix(candidate: &Path, root: &Path) -> Option<Vec<OsString>> {
    let (cand_drive, cand_normals) = extract_disk_and_normals(candidate)?;
    let (root_drive, root_normals) = extract_disk_and_normals(root)?;
    if cand_drive != root_drive || cand_normals.len() < root_normals.len() {
        return None;
    }
    for (c, r) in cand_normals.iter().zip(root_normals.iter()) {
        if !os_segment_eq(c, r) {
            return None;
        }
    }
    Some(cand_normals[root_normals.len()..].to_vec())
}

fn ensure_jailed_parent_dirs(
    canon_root: &Path,
    parent_components: &[OsString],
    raw_path: &str,
) -> Result<PathBuf, SandboxPolicyError> {
    let mut cur = canon_root.to_path_buf();
    for seg in parent_components {
        // Verify existing ancestor stays inside canonical jail root BEFORE creating any child dir.
        let canon_cur = fs::canonicalize(&cur).map_err(|e| SandboxPolicyError::FsIoError {
            path: raw_path.to_string(),
            message: format!("failed to canonicalize ancestor directory: {e}"),
        })?;
        if !canon_cur.starts_with(canon_root) {
            return Err(SandboxPolicyError::PathEscape {
                path: raw_path.to_string(),
                reason: "ancestor directory escaped jail root".into(),
            });
        }
        cur = canon_cur;
        cur.push(seg);

        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if is_symlink_or_reparse_point(&meta) {
                    return Err(SandboxPolicyError::PathEscape {
                        path: raw_path.to_string(),
                        reason: "symlink or NTFS junction in write directory path is forbidden".into(),
                    });
                }
                if !meta.is_dir() {
                    return Err(SandboxPolicyError::FsIoError {
                        path: raw_path.to_string(),
                        message: "parent path component is not a directory".into(),
                    });
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                fs::create_dir(&cur).map_err(|ce| SandboxPolicyError::FsIoError {
                    path: raw_path.to_string(),
                    message: ce.to_string(),
                })?;
                let created_meta =
                    fs::symlink_metadata(&cur).map_err(|me| SandboxPolicyError::FsIoError {
                        path: raw_path.to_string(),
                        message: me.to_string(),
                    })?;
                if is_symlink_or_reparse_point(&created_meta) {
                    return Err(SandboxPolicyError::PathEscape {
                        path: raw_path.to_string(),
                        reason: "created directory was replaced by a symlink or NTFS junction".into(),
                    });
                }
            }
            Err(e) => {
                return Err(SandboxPolicyError::FsIoError {
                    path: raw_path.to_string(),
                    message: e.to_string(),
                });
            }
        }
    }

    let final_parent = fs::canonicalize(&cur).map_err(|e| SandboxPolicyError::FsIoError {
        path: raw_path.to_string(),
        message: format!("failed to canonicalize parent directory: {e}"),
    })?;
    if !final_parent.starts_with(canon_root) {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "parent directory escaped jail root".into(),
        });
    }
    Ok(final_parent)
}

fn verify_components_inside_root(
    canon_root: &Path,
    rel_components: &[OsString],
    raw_path: &str,
    for_write: bool,
) -> Result<PathBuf, SandboxPolicyError> {
    if rel_components.is_empty() {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "cannot target jail root directory itself as a file".into(),
        });
    }

    let mut cur = canon_root.to_path_buf();
    for (idx, seg) in rel_components.iter().enumerate() {
        let is_last = idx + 1 == rel_components.len();
        cur.push(seg);

        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if is_symlink_or_reparse_point(&meta) {
                    return Err(SandboxPolicyError::PathEscape {
                        path: raw_path.to_string(),
                        reason: "symlink or NTFS junction inside jail path is forbidden".into(),
                    });
                }
                if is_last && meta.is_dir() {
                    return Err(SandboxPolicyError::FsIoError {
                        path: raw_path.to_string(),
                        message: "target path is a directory".into(),
                    });
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if !for_write {
                    return Err(SandboxPolicyError::FsIoError {
                        path: raw_path.to_string(),
                        message: format!("file not found: {e}"),
                    });
                }
            }
            Err(e) => {
                return Err(SandboxPolicyError::FsIoError {
                    path: raw_path.to_string(),
                    message: e.to_string(),
                });
            }
        }
    }

    if !for_write {
        let final_canon = fs::canonicalize(&cur).map_err(|e| SandboxPolicyError::FsIoError {
            path: raw_path.to_string(),
            message: e.to_string(),
        })?;
        if !final_canon.starts_with(canon_root) {
            return Err(SandboxPolicyError::PathEscape {
                path: raw_path.to_string(),
                reason: "canonicalized path leaves allowed jail directory".into(),
            });
        }
        Ok(final_canon)
    } else {
        Ok(cur)
    }
}

fn canonicalize_allow_dirs(
    allow_dirs: &[PathBuf],
    raw_path: &str,
) -> Result<Vec<(PathBuf, PathBuf)>, SandboxPolicyError> {
    if allow_dirs.is_empty() {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "no allow_dirs configured in sandbox policy".into(),
        });
    }
    let cwd = std::env::current_dir().ok();
    let mut roots = Vec::new();
    for dir in allow_dirs {
        if let Ok(canon) = fs::canonicalize(dir) {
            if canon.is_dir() {
                let abs_orig = if dir.is_absolute() {
                    dir.clone()
                } else if let Some(ref c) = cwd {
                    c.join(dir)
                } else {
                    canon.clone()
                };
                roots.push((abs_orig, canon));
            }
        }
    }
    if roots.is_empty() {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "none of the configured allow_dirs exist as directories".into(),
        });
    }
    Ok(roots)
}

fn resolve_jailed_components(
    allow_dirs: &[PathBuf],
    raw_path: &str,
) -> Result<(PathBuf, Vec<OsString>), SandboxPolicyError> {
    validate_raw_path_lexical(raw_path)?;
    let roots = canonicalize_allow_dirs(allow_dirs, raw_path)?;

    let candidate = Path::new(raw_path);
    let is_abs_or_rooted = candidate.is_absolute()
        || candidate.has_root()
        || raw_path.starts_with('/')
        || raw_path.starts_with('\\');

    if is_abs_or_rooted {
        if !candidate.is_absolute() {
            return Err(SandboxPolicyError::PathEscape {
                path: raw_path.to_string(),
                reason: "absolute/rooted path escapes allowed jail directories".into(),
            });
        }

        // AG-06: Match canonical/configured jail root lexically BEFORE touching the filesystem!
        for (abs_orig, canon_root) in &roots {
            if let Some(rel_components) = lexical_strip_jail_prefix(candidate, canon_root)
                .or_else(|| lexical_strip_jail_prefix(candidate, abs_orig))
            {
                if rel_components.is_empty() {
                    return Err(SandboxPolicyError::PathEscape {
                        path: raw_path.to_string(),
                        reason: "cannot target jail root directory itself as a file".into(),
                    });
                }
                return Ok((canon_root.clone(), rel_components));
            }
        }

        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "absolute path is outside all configured allow_dirs".into(),
        });
    }

    let rel_components: Vec<OsString> = candidate
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s.to_os_string()),
            _ => None,
        })
        .collect();
    if rel_components.is_empty() {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "path resolves to empty component list".into(),
        });
    }

    Ok((roots[0].1.clone(), rel_components))
}

fn resolve_jailed_path(
    allow_dirs: &[PathBuf],
    raw_path: &str,
    for_write: bool,
) -> Result<(PathBuf, PathBuf), SandboxPolicyError> {
    validate_raw_path_lexical(raw_path)?;
    let roots = canonicalize_allow_dirs(allow_dirs, raw_path)?;

    let candidate = Path::new(raw_path);
    let is_abs_or_rooted = candidate.is_absolute()
        || candidate.has_root()
        || raw_path.starts_with('/')
        || raw_path.starts_with('\\');

    if is_abs_or_rooted {
        if !candidate.is_absolute() {
            return Err(SandboxPolicyError::PathEscape {
                path: raw_path.to_string(),
                reason: "absolute/rooted path escapes allowed jail directories".into(),
            });
        }

        // AG-06: Match jail root prefix lexically BEFORE any exists()/canonicalize() syscall!
        for (abs_orig, canon_root) in &roots {
            if let Some(rel_components) = lexical_strip_jail_prefix(candidate, canon_root)
                .or_else(|| lexical_strip_jail_prefix(candidate, abs_orig))
            {
                let resolved = verify_components_inside_root(
                    canon_root,
                    &rel_components,
                    raw_path,
                    for_write,
                )?;
                return Ok((canon_root.clone(), resolved));
            }
        }

        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "absolute path is outside all configured allow_dirs".into(),
        });
    }

    let rel_components: Vec<OsString> = candidate
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s.to_os_string()),
            _ => None,
        })
        .collect();
    if rel_components.is_empty() {
        return Err(SandboxPolicyError::PathEscape {
            path: raw_path.to_string(),
            reason: "path resolves to empty component list".into(),
        });
    }

    if for_write {
        let root = &roots[0].1;
        let resolved = verify_components_inside_root(root, &rel_components, raw_path, true)?;
        Ok((root.clone(), resolved))
    } else {
        let mut last_err = SandboxPolicyError::FsIoError {
            path: raw_path.to_string(),
            message: "file not found in allowed jail directories".into(),
        };
        for (_, root) in &roots {
            match verify_components_inside_root(root, &rel_components, raw_path, false) {
                Ok(resolved) => return Ok((root.clone(), resolved)),
                Err(escape @ SandboxPolicyError::PathEscape { .. }) => return Err(escape),
                Err(other) => last_err = other,
            }
        }
        Err(last_err)
    }
}

#[derive(Debug, Clone)]
struct ParsedHttpUrl {
    scheme: String,
    host: String,
    port: u16,
    canonical_host_port: String,
    path_and_query: String,
}

impl ParsedHttpUrl {
    fn canonical_url(&self) -> String {
        format!(
            "{}://{}{}",
            self.scheme, self.canonical_host_port, self.path_and_query
        )
    }

    fn http_host_header(&self) -> String {
        let is_default_port =
            (self.scheme == "http" && self.port == 80) || (self.scheme == "https" && self.port == 443);
        if is_default_port {
            if self.host.contains(':') {
                format!("[{}]", self.host)
            } else {
                self.host.clone()
            }
        } else {
            self.canonical_host_port.clone()
        }
    }
}

fn parse_http_url(raw: &str) -> Result<ParsedHttpUrl, SandboxPolicyError> {
    if raw.is_empty()
        || raw
            .bytes()
            .any(|b| b < 0x21 || b == 0x7F || b == b'\r' || b == b'\n')
    {
        return Err(SandboxPolicyError::InvalidUrl {
            url: raw.to_string(),
            reason: "URL contains whitespace or control characters".into(),
        });
    }

    let Some(scheme_end) = raw.find("://") else {
        return Err(SandboxPolicyError::InvalidUrl {
            url: raw.to_string(),
            reason: "missing 'http://' or 'https://' scheme".into(),
        });
    };
    let scheme_raw = &raw[..scheme_end];
    let scheme = scheme_raw.to_ascii_lowercase();
    let default_port = match scheme.as_str() {
        "http" => 80u16,
        "https" => 443u16,
        _ => {
            return Err(SandboxPolicyError::InvalidUrl {
                url: raw.to_string(),
                reason: format!(
                    "unsupported scheme '{scheme_raw}' (only 'http' and 'https' are allowed)"
                ),
            });
        }
    };

    let rest = &raw[scheme_end + 3..];
    let rest_no_frag = rest.split('#').next().unwrap_or(rest);

    let (authority, path_and_query) = match rest_no_frag.find(['/', '?']) {
        Some(idx) => {
            let auth = &rest_no_frag[..idx];
            let tail = &rest_no_frag[idx..];
            let pq = if tail.starts_with('?') {
                format!("/{tail}")
            } else {
                tail.to_string()
            };
            (auth, pq)
        }
        None => (rest_no_frag, "/".to_string()),
    };

    if authority.is_empty() {
        return Err(SandboxPolicyError::InvalidUrl {
            url: raw.to_string(),
            reason: "missing authority host".into(),
        });
    }
    if authority.contains('@') {
        return Err(SandboxPolicyError::InvalidUrl {
            url: raw.to_string(),
            reason: "embedded userinfo '@' in URL authority is forbidden".into(),
        });
    }

    let (host, port, canonical_host_port) = if let Some(after_bracket) = authority.strip_prefix('[')
    {
        let Some(close_idx) = after_bracket.find(']') else {
            return Err(SandboxPolicyError::InvalidUrl {
                url: raw.to_string(),
                reason: "unclosed IPv6 literal in authority".into(),
            });
        };
        let ipv6_host = after_bracket[..close_idx].to_ascii_lowercase();
        if ipv6_host.is_empty() {
            return Err(SandboxPolicyError::InvalidUrl {
                url: raw.to_string(),
                reason: "empty IPv6 literal".into(),
            });
        }
        let port_tail = &after_bracket[close_idx + 1..];
        let port = if port_tail.is_empty() {
            default_port
        } else if let Some(p_str) = port_tail.strip_prefix(':') {
            parse_valid_port(p_str, raw)?
        } else {
            return Err(SandboxPolicyError::InvalidUrl {
                url: raw.to_string(),
                reason: "invalid trailing characters after IPv6 literal".into(),
            });
        };
        let canonical = format!("[{ipv6_host}]:{port}");
        (ipv6_host, port, canonical)
    } else {
        let mut parts = authority.split(':');
        let raw_host = parts.next().unwrap_or("");
        let raw_port = parts.next();
        if parts.next().is_some() || raw_host.is_empty() {
            return Err(SandboxPolicyError::InvalidUrl {
                url: raw.to_string(),
                reason: "malformed host:port authority".into(),
            });
        }
        let host_lower = raw_host.to_ascii_lowercase();
        let port = match raw_port {
            None => default_port,
            Some(p_str) => parse_valid_port(p_str, raw)?,
        };
        let canonical = format!("{host_lower}:{port}");
        (host_lower, port, canonical)
    };

    Ok(ParsedHttpUrl {
        scheme,
        host,
        port,
        canonical_host_port,
        path_and_query,
    })
}

fn parse_valid_port(p_str: &str, raw_url: &str) -> Result<u16, SandboxPolicyError> {
    let port = p_str.parse::<u16>().map_err(|_| SandboxPolicyError::InvalidUrl {
        url: raw_url.to_string(),
        reason: format!("invalid port '{p_str}'"),
    })?;
    if port == 0 {
        return Err(SandboxPolicyError::InvalidUrl {
            url: raw_url.to_string(),
            reason: "port 0 is invalid".into(),
        });
    }
    Ok(port)
}

fn percent_decode_ascii(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let (Some(hi), Some(lo)) = (hex_nibble(bytes[i + 1]), hex_nibble(bytes[i + 2])) {
                out.push((hi << 4) | lo);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn has_unsafe_path_traversal(path_and_query: &str) -> bool {
    if path_and_query.contains('\\') || path_and_query.contains("..") {
        return true;
    }
    let lower = path_and_query.to_ascii_lowercase();
    if lower.contains("%2e%2e")
        || lower.contains(".%2e")
        || lower.contains("%2e.")
        || lower.contains("%5c")
        || lower.contains("%00")
    {
        return true;
    }
    let path_only = path_and_query.split('?').next().unwrap_or(path_and_query);
    let path_lower = path_only.to_ascii_lowercase();
    // AG-35: Reject encoded slash (`%2f`), double/multi-encoding (`%25`), and empty/double slash (`//`)
    // path segments to eliminate proxy/upstream route-prefix normalization differentials.
    if path_lower.contains("%2f") || path_lower.contains("%25") || path_only.contains("//") {
        return true;
    }
    let decoded = percent_decode_ascii(path_only);
    if decoded.contains('\\')
        || decoded.contains('\0')
        || decoded.contains("..")
        || decoded.contains("//")
    {
        return true;
    }
    decoded.split('/').any(|seg| seg == ".." || seg == ".")
}

fn path_matches_prefix(path_and_query: &str, raw_prefix: &str) -> bool {
    let prefix = raw_prefix.trim();
    if prefix.is_empty()
        || !prefix.starts_with('/')
        || prefix.contains('?')
        || has_unsafe_path_traversal(prefix)
    {
        return false;
    }
    if !path_and_query.starts_with('/') || has_unsafe_path_traversal(path_and_query) {
        return false;
    }
    let path_only = path_and_query.split('?').next().unwrap_or(path_and_query);
    if prefix == "/" {
        return true;
    }
    if prefix.ends_with('/') {
        return path_only.starts_with(prefix);
    }
    match path_only.strip_prefix(prefix) {
        Some(rest) => rest.is_empty() || rest.starts_with('/'),
        None => false,
    }
}

/// Returns `true` if `ip` belongs to a private, loopback, link-local/cloud-metadata,
/// unspecified (`0.0.0.0/8` / `::`), CGNAT (`100.64.0.0/10`), multicast, broadcast/reserved,
/// IPv6 ULA (`fc00::/7`), IPv6 link-local (`fe80::/10`), or IPv4-mapped private IPv6 range.
pub fn is_private_or_internal_ip(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(v4) => is_private_or_internal_ipv4(v4),
        IpAddr::V6(v6) => is_private_or_internal_ipv6(v6),
    }
}

fn is_private_or_internal_ipv4(v4: Ipv4Addr) -> bool {
    let o = v4.octets();
    // RFC 6890 non-globally-reachable IPv4 blocks:
    // - 0.0.0.0/8 ("this network" / unspecified)
    // - 10.0.0.0/8, 172.16.0.0/12, 192.168.0.0/16 (RFC 1918 private)
    // - 100.64.0.0/10 (RFC 6598 CGNAT)
    // - 127.0.0.0/8 (loopback)
    // - 169.254.0.0/16 (link-local / cloud metadata)
    // - 192.0.0.0/24 (IETF Protocol Assignments)
    // - 192.0.2.0/24, 198.51.100.0/24, 203.0.113.0/24 (TEST-NET-1/2/3, RFC 5737)
    // - 192.88.99.0/24 (deprecated 6to4 Relay Anycast, RFC 7526)
    // - 198.18.0.0/15 (Benchmarking, RFC 2544)
    // - 224.0.0.0/4 (multicast), 240.0.0.0/4 (reserved), 255.255.255.255/32 (broadcast)
    v4.is_loopback()
        || v4.is_private()
        || v4.is_link_local()
        || o[0] == 0
        || (o[0] == 100 && (o[1] & 0xC0) == 64)
        || (o[0] == 192 && o[1] == 0 && (o[2] == 0 || o[2] == 2))
        || (o[0] == 192 && o[1] == 88 && o[2] == 99)
        || (o[0] == 198 && (o[1] & 0xFE) == 18)
        || (o[0] == 198 && o[1] == 51 && o[2] == 100)
        || (o[0] == 203 && o[1] == 0 && o[2] == 113)
        || v4.is_multicast()
        || v4.is_broadcast()
        || o[0] >= 240
}

fn is_private_or_internal_ipv6(v6: Ipv6Addr) -> bool {
    if v6.is_loopback() || v6.is_unspecified() || v6.is_multicast() {
        return true;
    }
    if let Some(v4) = v6.to_ipv4_mapped() {
        return is_private_or_internal_ipv4(v4);
    }
    if let Some(v4) = v6.to_ipv4() {
        return is_private_or_internal_ipv4(v4);
    }
    let segs = v6.segments();
    // Unique Local Addresses (ULA): fc00::/7
    if (segs[0] & 0xFE00) == 0xFC00 {
        return true;
    }
    // Link-Local Unicast: fe80::/10
    if (segs[0] & 0xFFC0) == 0xFE80 {
        return true;
    }
    // Deprecated Site-Local: fec0::/10
    if (segs[0] & 0xFFC0) == 0xFEC0 {
        return true;
    }
    // RFC 6890 non-globally-reachable / tunneling IPv6 ranges (AG-27):
    // - 100::/64 (Discard-Only, RFC 6666)
    if segs[0] == 0x0100 && segs[1] == 0 && segs[2] == 0 && segs[3] == 0 {
        return true;
    }
    // - 64:ff9b:1::/48 (Local-Use IPv4/IPv6 Translation, RFC 8215)
    if segs[0] == 0x0064 && segs[1] == 0xFF9B && segs[2] == 0x0001 {
        return true;
    }
    // - 2002::/16 (6to4 tunneling, RFC 3056)
    if segs[0] == 0x2002 {
        return true;
    }
    // - 2001::/32 (Teredo tunneling, RFC 4380)
    if segs[0] == 0x2001 && segs[1] == 0x0000 {
        return true;
    }
    // - 2001:2::/48 (Benchmarking, RFC 5180)
    if segs[0] == 0x2001 && segs[1] == 0x0002 && segs[2] == 0x0000 {
        return true;
    }
    // - 2001:10::/28 (Deprecated ORCHID, RFC 4843) & 2001:20::/28 (ORCHIDv2, RFC 7343)
    if segs[0] == 0x2001 && ((segs[1] & 0xFFF0) == 0x0010 || (segs[1] & 0xFFF0) == 0x0020) {
        return true;
    }
    // - 2001:db8::/32 (Documentation, RFC 3849)
    if segs[0] == 0x2001 && segs[1] == 0x0DB8 {
        return true;
    }
    // NAT64 well-known prefix 64:ff9b::/96 embedding an IPv4 address in the low 32 bits
    if segs[0] == 0x0064 && segs[1] == 0xFF9B && segs[2..6] == [0, 0, 0, 0] {
        let embedded = Ipv4Addr::new(
            (segs[6] >> 8) as u8,
            (segs[6] & 0xFF) as u8,
            (segs[7] >> 8) as u8,
            (segs[7] & 0xFF) as u8,
        );
        return is_private_or_internal_ipv4(embedded);
    }
    // SIIT IPv4-translated prefix ::ffff:0:0:0/96 (RFC 2765)
    if segs[0..4] == [0, 0, 0, 0] && segs[4] == 0xFFFF && segs[5] == 0 {
        let embedded = Ipv4Addr::new(
            (segs[6] >> 8) as u8,
            (segs[6] & 0xFF) as u8,
            (segs[7] >> 8) as u8,
            (segs[7] & 0xFF) as u8,
        );
        return is_private_or_internal_ipv4(embedded);
    }
    false
}

fn resolve_and_validate_addrs(
    url: &ParsedHttpUrl,
    block_private_ips: bool,
    deadline: Instant,
    timeout_ms: u64,
) -> Result<Vec<SocketAddr>, SandboxPolicyError> {
    let addrs: Vec<SocketAddr> = if let Ok(ip) = url.host.parse::<IpAddr>() {
        vec![SocketAddr::new(ip, url.port)]
    } else {
        // AG-27: Enforce HTTP deadline across blocking OS DNS resolution.
        let rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
        let host = url.host.clone();
        let port = url.port;
        let (tx, rx) = mpsc::channel();
        std::thread::Builder::new()
            .name("axiom-dns-resolve".to_string())
            .stack_size(256 * 1024)
            .spawn(move || {
                let res = (host.as_str(), port)
                    .to_socket_addrs()
                    .map(|it| it.collect::<Vec<SocketAddr>>());
                let _ = tx.send(res);
            })
            .map_err(|e| SandboxPolicyError::HttpTransportError {
                message: format!(
                    "failed to spawn DNS resolver for '{}': {e}",
                    url.canonical_host_port
                ),
            })?;
        match rx.recv_timeout(rem) {
            Ok(Ok(resolved)) => resolved,
            Ok(Err(e)) => {
                return Err(SandboxPolicyError::HttpTransportError {
                    message: format!("failed to resolve '{}': {e}", url.canonical_host_port),
                });
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                return Err(SandboxPolicyError::HttpTimeout {
                    host_port: url.canonical_host_port.clone(),
                    timeout_ms,
                });
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                return Err(SandboxPolicyError::HttpTransportError {
                    message: format!(
                        "DNS resolver channel disconnected for '{}'",
                        url.canonical_host_port
                    ),
                });
            }
        }
    };
    if addrs.is_empty() {
        return Err(SandboxPolicyError::HttpTransportError {
            message: format!(
                "no socket addresses resolved for '{}'",
                url.canonical_host_port
            ),
        });
    }
    if block_private_ips {
        for addr in &addrs {
            if is_private_or_internal_ip(addr.ip()) {
                return Err(SandboxPolicyError::PrivateIpBlocked {
                    host_port: url.canonical_host_port.clone(),
                    ip: addr.ip().to_string(),
                });
            }
        }
    }
    Ok(addrs)
}

struct ResolvedSecretHeader {
    header_name: String,
    header_value: Zeroizing<String>,
    raw_secret: Zeroizing<String>,
    audit_label: String,
}

fn percent_encode_rfc3986(s: &str, uppercase: bool) -> String {
    let hex: &[u8; 16] = if uppercase {
        b"0123456789ABCDEF"
    } else {
        b"0123456789abcdef"
    };
    let mut out = String::with_capacity(s.len() * 3);
    for &b in s.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~') {
            out.push(b as char);
        } else {
            out.push('%');
            out.push(hex[(b >> 4) as usize] as char);
            out.push(hex[(b & 0x0F) as usize] as char);
        }
    }
    out
}

fn scrub_text_with_secrets(text: &str, secrets: &[Zeroizing<String>]) -> String {
    if secrets.is_empty() || text.is_empty() {
        return text.to_string();
    }
    const REDACTED: &str = "[REDACTED_SECRET]";
    let mut out = text.to_string();
    for secret in secrets {
        let s = secret.as_str();
        if s.is_empty() {
            continue;
        }
        if out.contains(s) {
            out = out.replace(s, REDACTED);
        }
        let url_upper = percent_encode_rfc3986(s, true);
        if url_upper != s && out.contains(&url_upper) {
            out = out.replace(&url_upper, REDACTED);
        }
        let url_lower = percent_encode_rfc3986(s, false);
        if url_lower != s && url_lower != url_upper && out.contains(&url_lower) {
            out = out.replace(&url_lower, REDACTED);
        }
        if s.len() >= 4 {
            let b64_std = base64::engine::general_purpose::STANDARD.encode(s.as_bytes());
            if out.contains(&b64_std) {
                out = out.replace(&b64_std, REDACTED);
            }
            let b64_std_nopad =
                base64::engine::general_purpose::STANDARD_NO_PAD.encode(s.as_bytes());
            if b64_std_nopad != b64_std && out.contains(&b64_std_nopad) {
                out = out.replace(&b64_std_nopad, REDACTED);
            }
            let b64_url = base64::engine::general_purpose::URL_SAFE.encode(s.as_bytes());
            if b64_url != b64_std && out.contains(&b64_url) {
                out = out.replace(&b64_url, REDACTED);
            }
            let b64_url_nopad =
                base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(s.as_bytes());
            if b64_url_nopad != b64_url
                && b64_url_nopad != b64_std_nopad
                && out.contains(&b64_url_nopad)
            {
                out = out.replace(&b64_url_nopad, REDACTED);
            }
        }
    }
    out
}

fn is_http_token_byte(b: u8) -> bool {
    matches!(
        b,
        b'!' | b'#'
            | b'$'
            | b'%'
            | b'&'
            | b'\''
            | b'*'
            | b'+'
            | b'-'
            | b'.'
            | b'^'
            | b'_'
            | b'`'
            | b'|'
            | b'~'
            | b'0'..=b'9'
            | b'A'..=b'Z'
            | b'a'..=b'z'
    )
}

fn is_reserved_transport_header(header_name: &str) -> bool {
    matches!(
        header_name.to_ascii_lowercase().as_str(),
        "host" | "content-length" | "transfer-encoding" | "connection"
    )
}

fn has_forbidden_header_value_chars(s: &str) -> bool {
    s.bytes()
        .any(|b| b == 0 || b == b'\r' || b == b'\n' || (b < 0x20 && b != b'\t') || b == 0x7F)
}

fn resolve_secret_headers(
    bindings: &[SecretHeaderBinding],
    url: &ParsedHttpUrl,
) -> Result<Vec<ResolvedSecretHeader>, SandboxPolicyError> {
    let mut out = Vec::new();
    for binding in bindings {
        let scheme = binding.scheme.trim().to_ascii_lowercase();
        if scheme != url.scheme {
            continue;
        }
        let norm_hp = normalize_host_port_for_scheme(&binding.host_port, &scheme);
        if norm_hp.is_empty() || norm_hp != url.canonical_host_port {
            continue;
        }
        if !path_matches_prefix(&url.path_and_query, &binding.path_prefix) {
            continue;
        }

        let header_name = binding.header_name.as_str();
        if header_name.is_empty()
            || !header_name.bytes().all(is_http_token_byte)
            || is_reserved_transport_header(header_name)
        {
            return Err(SandboxPolicyError::HttpTransportError {
                message: "secret header binding has invalid or reserved HTTP header name".into(),
            });
        }

        let env_var = binding.env_var.as_str();
        if env_var.is_empty()
            || env_var
                .bytes()
                .any(|b| b <= 0x20 || b == 0x7F || b == b'=')
        {
            return Err(SandboxPolicyError::HttpTransportError {
                message: "secret header binding has invalid environment variable name".into(),
            });
        }

        if has_forbidden_header_value_chars(&binding.value_prefix) {
            return Err(SandboxPolicyError::HttpTransportError {
                message: format!(
                    "secret binding '{header_name}' via env:{env_var} rejected: invalid control characters in value_prefix"
                ),
            });
        }

        let env_val = Zeroizing::new(
            std::env::var(env_var).map_err(|_| SandboxPolicyError::HttpTransportError {
                message: format!(
                    "secret binding '{header_name}' failed: environment variable '{env_var}' is not set"
                ),
            })?,
        );

        if env_val.is_empty() {
            return Err(SandboxPolicyError::HttpTransportError {
                message: format!(
                    "secret binding '{header_name}' via env:{env_var} rejected: empty secret value"
                ),
            });
        }

        if has_forbidden_header_value_chars(&env_val) {
            return Err(SandboxPolicyError::HttpTransportError {
                message: format!(
                    "secret binding '{header_name}' via env:{env_var} rejected: invalid control characters in secret value"
                ),
            });
        }

        let mut header_value =
            Zeroizing::new(String::with_capacity(binding.value_prefix.len() + env_val.len()));
        header_value.push_str(&binding.value_prefix);
        header_value.push_str(&env_val);

        out.push(ResolvedSecretHeader {
            header_name: header_name.to_string(),
            header_value,
            raw_secret: env_val,
            audit_label: format!("{header_name} via env:{env_var}"),
        });
    }
    Ok(out)
}

fn build_tls_client_config(
    custom_ca_pem: Option<&[u8]>,
) -> Result<rustls::ClientConfig, SandboxPolicyError> {
    let mut root_store = rustls::RootCertStore::empty();
    root_store.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());

    if let Some(pem_bytes) = custom_ca_pem {
        use rustls_pki_types::pem::PemObject;
        use rustls_pki_types::CertificateDer;

        let mut added = 0usize;
        for cert_res in CertificateDer::pem_slice_iter(pem_bytes) {
            let cert = cert_res.map_err(|e| SandboxPolicyError::HttpTransportError {
                message: format!("invalid custom_ca_pem certificate: {e}"),
            })?;
            root_store
                .add(cert)
                .map_err(|e| SandboxPolicyError::HttpTransportError {
                    message: format!("failed to add custom_ca_pem certificate to trust store: {e}"),
                })?;
            added += 1;
        }
        if added == 0 {
            return Err(SandboxPolicyError::HttpTransportError {
                message: "custom_ca_pem contained no valid PEM certificates".into(),
            });
        }
    }

    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let config = rustls::ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .map_err(|e| SandboxPolicyError::HttpTransportError {
            message: format!("failed to configure TLS protocol versions: {e}"),
        })?
        .with_root_certificates(root_store)
        .with_no_client_auth();
    Ok(config)
}

enum HttpTransport {
    Plain(TcpStream),
    Tls(Box<rustls::StreamOwned<rustls::ClientConnection, TcpStream>>),
}

impl HttpTransport {
    fn set_read_timeout(&self, dur: Option<Duration>) -> io::Result<()> {
        match self {
            Self::Plain(s) => s.set_read_timeout(dur),
            Self::Tls(s) => s.get_ref().set_read_timeout(dur),
        }
    }

    fn set_write_timeout(&self, dur: Option<Duration>) -> io::Result<()> {
        match self {
            Self::Plain(s) => s.set_write_timeout(dur),
            Self::Tls(s) => s.get_ref().set_write_timeout(dur),
        }
    }
}

impl Read for HttpTransport {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::Plain(s) => s.read(buf),
            Self::Tls(s) => s.read(buf),
        }
    }
}

impl Write for HttpTransport {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match self {
            Self::Plain(s) => s.write(buf),
            Self::Tls(s) => s.write(buf),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::Plain(s) => s.flush(),
            Self::Tls(s) => s.flush(),
        }
    }
}

fn resolve_redirect_url(
    base: &ParsedHttpUrl,
    location: &str,
) -> Result<ParsedHttpUrl, SandboxPolicyError> {
    let loc = location.trim();
    if loc.is_empty() || loc.bytes().any(|b| b < 0x21 || b == 0x7F) {
        return Err(SandboxPolicyError::RedirectHostNotAllowed {
            from_host: base.canonical_host_port.clone(),
            target_host: "<invalid-location>".into(),
            location: location.to_string(),
        });
    }

    let resolved = if let Some(rest) = loc.strip_prefix("//") {
        let full = format!("{}://{rest}", base.scheme);
        parse_http_url(&full).map_err(|_| SandboxPolicyError::RedirectHostNotAllowed {
            from_host: base.canonical_host_port.clone(),
            target_host: rest.split('/').next().unwrap_or("<unknown>").to_string(),
            location: location.to_string(),
        })?
    } else if let Some(scheme_idx) = loc.find("://") {
        let scheme = &loc[..scheme_idx];
        if !scheme.eq_ignore_ascii_case("http") && !scheme.eq_ignore_ascii_case("https") {
            let target_host = loc[scheme_idx + 3..]
                .split(['/', '?', '#'])
                .next()
                .unwrap_or("<disallowed-scheme>")
                .to_string();
            return Err(SandboxPolicyError::RedirectHostNotAllowed {
                from_host: base.canonical_host_port.clone(),
                target_host: format!("{scheme}://{target_host}"),
                location: location.to_string(),
            });
        }
        parse_http_url(loc).map_err(|_| SandboxPolicyError::RedirectHostNotAllowed {
            from_host: base.canonical_host_port.clone(),
            target_host: "<malformed-redirect>".into(),
            location: location.to_string(),
        })?
    } else {
        // Reject scheme-like colon prefixes without `://` (e.g. `javascript:`, `file:`, `data:`)
        let first_seg = loc.split(['/', '?', '#']).next().unwrap_or("");
        if first_seg.contains(':') {
            return Err(SandboxPolicyError::RedirectHostNotAllowed {
                from_host: base.canonical_host_port.clone(),
                target_host: first_seg.to_string(),
                location: location.to_string(),
            });
        }

        // Relative redirect stays on the same scheme and canonical host:port
        let clean_loc = loc.split('#').next().unwrap_or(loc);
        let path_and_query = if clean_loc.starts_with('/') {
            clean_loc.to_string()
        } else if clean_loc.starts_with('?') {
            let base_path = base.path_and_query.split('?').next().unwrap_or("/");
            format!("{base_path}{clean_loc}")
        } else {
            let base_path = base.path_and_query.split('?').next().unwrap_or("/");
            let dir = match base_path.rfind('/') {
                Some(i) => &base_path[..=i],
                None => "/",
            };
            format!("{dir}{clean_loc}")
        };

        ParsedHttpUrl {
            scheme: base.scheme.clone(),
            host: base.host.clone(),
            port: base.port,
            canonical_host_port: base.canonical_host_port.clone(),
            path_and_query,
        }
    };

    // Unconditionally reject `https` -> `http` scheme downgrades on 3xx redirects.
    if base.scheme == "https" && resolved.scheme != "https" {
        return Err(SandboxPolicyError::RedirectHostNotAllowed {
            from_host: base.canonical_host_port.clone(),
            target_host: format!("{}://{}", resolved.scheme, resolved.canonical_host_port),
            location: location.to_string(),
        });
    }

    Ok(resolved)
}

fn remaining_or_timeout(
    deadline: Instant,
    host_port: &str,
    timeout_ms: u64,
) -> Result<Duration, SandboxPolicyError> {
    let now = Instant::now();
    if now >= deadline {
        Err(SandboxPolicyError::HttpTimeout {
            host_port: host_port.to_string(),
            timeout_ms,
        })
    } else {
        Ok(deadline.saturating_duration_since(now))
    }
}

fn map_io_err(e: io::Error, host_port: &str, timeout_ms: u64) -> SandboxPolicyError {
    if matches!(e.kind(), io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock) {
        SandboxPolicyError::HttpTimeout {
            host_port: host_port.to_string(),
            timeout_ms,
        }
    } else {
        SandboxPolicyError::HttpTransportError {
            message: format!("{host_port}: {e}"),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn execute_single_http11_request(
    policy: &CapabilitySandboxPolicy,
    url: &ParsedHttpUrl,
    method: &str,
    content_type: Option<&str>,
    body: &str,
    deadline: Instant,
    timeout_ms: u64,
    max_response_bytes: usize,
    applied_secret_labels: &mut Vec<String>,
    tracked_secrets: &mut Vec<Zeroizing<String>>,
) -> Result<(u16, BTreeMap<String, String>, String), SandboxPolicyError> {
    let _ = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;

    // 1. Resolve DNS once within deadline and validate EVERY resolved IP against RFC 6890
    //    SSRF blocks BEFORE connecting or resolving any secret credentials.
    let addrs = resolve_and_validate_addrs(url, policy.block_private_ips, deadline, timeout_ms)?;

    // 2. Evaluate & validate matching Zero-Secret Host Credential Broker bindings for the
    //    CURRENT validated URL only (never reused across redirects unless re-matched).
    let secret_headers = resolve_secret_headers(&policy.secret_bindings, url)?;
    for sh in &secret_headers {
        if !tracked_secrets
            .iter()
            .any(|existing| existing.as_str() == sh.raw_secret.as_str())
        {
            tracked_secrets.push(sh.raw_secret.clone());
        }
    }

    // 3. Connect directly to the validated SocketAddr(s).
    let mut tcp_stream = None;
    let mut last_connect_err = None;
    for addr in addrs {
        let step_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
        match TcpStream::connect_timeout(&addr, step_rem) {
            Ok(s) => {
                tcp_stream = Some(s);
                break;
            }
            Err(e) => last_connect_err = Some(e),
        }
    }
    let tcp_stream = match tcp_stream {
        Some(s) => s,
        None => {
            return Err(map_io_err(
                last_connect_err.unwrap_or_else(|| io::Error::other("connection failed")),
                &url.canonical_host_port,
                timeout_ms,
            ));
        }
    };

    let io_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
    let _ = tcp_stream.set_write_timeout(Some(io_rem));
    let _ = tcp_stream.set_read_timeout(Some(io_rem));

    // 4. Wrap in pure-Rust TLS (`rustls`) if scheme is `https`, completing the TLS
    //    handshake and certificate verification BEFORE transmitting or auditing secrets.
    let mut stream = if url.scheme == "https" {
        let tls_config = build_tls_client_config(policy.custom_ca_pem.as_deref())?;
        let server_name = rustls::pki_types::ServerName::try_from(url.host.clone()).map_err(|_| {
            SandboxPolicyError::InvalidUrl {
                url: url.canonical_url(),
                reason: format!("invalid TLS SNI server name '{}'", url.host),
            }
        })?;
        let client_conn = rustls::ClientConnection::new(Arc::new(tls_config), server_name)
            .map_err(|e| SandboxPolicyError::HttpTransportError {
                message: format!("TLS client initialization failed for '{}': {e}", url.canonical_host_port),
            })?;
        let mut tls = rustls::StreamOwned::new(client_conn, tcp_stream);
        while tls.conn.is_handshaking() {
            let hs_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
            let _ = tls.sock.set_read_timeout(Some(hs_rem));
            let _ = tls.sock.set_write_timeout(Some(hs_rem));
            match tls.conn.complete_io(&mut tls.sock) {
                Ok(_) => {}
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(map_io_err(e, &url.canonical_host_port, timeout_ms)),
            }
        }
        HttpTransport::Tls(Box::new(tls))
    } else {
        HttpTransport::Plain(tcp_stream)
    };

    // 5. Serialize request & inject host-side secret headers (recording ONLY safe labels;
    //    zeroizing serialized request buffer immediately after transmission).
    let mut req = Zeroizing::new(format!(
        "{method} {} HTTP/1.1\r\nHost: {}\r\nUser-Agent: AXIOM-WASI-Sandbox/0.7\r\nAccept: */*\r\nAccept-Encoding: identity\r\nConnection: close\r\n",
        url.path_and_query,
        url.http_host_header()
    ));
    for sh in &secret_headers {
        req.push_str(&sh.header_name);
        req.push_str(": ");
        req.push_str(&sh.header_value);
        req.push_str("\r\n");
        applied_secret_labels.push(sh.audit_label.clone());
    }
    if method == "POST" || !body.is_empty() {
        if let Some(ct) = content_type {
            req.push_str(&format!("Content-Type: {ct}\r\n"));
        }
        req.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    req.push_str("\r\n");

    let wr_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
    let _ = stream.set_write_timeout(Some(wr_rem));
    stream
        .write_all(req.as_bytes())
        .map_err(|e| map_io_err(e, &url.canonical_host_port, timeout_ms))?;
    drop(req);
    drop(secret_headers);

    if !body.is_empty() {
        stream
            .write_all(body.as_bytes())
            .map_err(|e| map_io_err(e, &url.canonical_host_port, timeout_ms))?;
    }
    stream
        .flush()
        .map_err(|e| map_io_err(e, &url.canonical_host_port, timeout_ms))?;

    // Read headers until `\r\n\r\n` within bounded header cap
    let mut raw_buf: Vec<u8> = Vec::with_capacity(4096);
    let mut chunk = [0u8; 8192];
    let header_end;
    loop {
        if let Some(pos) = find_crlf_crlf(&raw_buf) {
            header_end = pos;
            break;
        }
        if raw_buf.len() > MAX_HTTP_HEADER_BYTES {
            return Err(SandboxPolicyError::ResponseTooLarge {
                bytes: raw_buf.len(),
                max_bytes: MAX_HTTP_HEADER_BYTES,
            });
        }
        let step_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
        let _ = stream.set_read_timeout(Some(step_rem));
        let n = stream
            .read(&mut chunk)
            .map_err(|e| map_io_err(e, &url.canonical_host_port, timeout_ms))?;
        if n == 0 {
            return Err(SandboxPolicyError::HttpTransportError {
                message: "unexpected EOF before HTTP response headers completed".into(),
            });
        }
        raw_buf.extend_from_slice(&chunk[..n]);
    }

    let header_bytes = &raw_buf[..header_end];
    let header_str =
        std::str::from_utf8(header_bytes).map_err(|_| SandboxPolicyError::InvalidUtf8 {
            context: "HTTP response headers".into(),
        })?;
    let mut lines = header_str.split("\r\n");
    let status_line = lines
        .next()
        .ok_or_else(|| SandboxPolicyError::HttpTransportError {
            message: "empty HTTP response status line".into(),
        })?;
    let mut status_parts = status_line.split_whitespace();
    let proto = status_parts.next().unwrap_or("");
    let code_str = status_parts.next().unwrap_or("");
    if !proto.starts_with("HTTP/1.") {
        return Err(SandboxPolicyError::HttpTransportError {
            message: format!("unsupported HTTP protocol version '{proto}'"),
        });
    }
    let status = code_str
        .parse::<u16>()
        .map_err(|_| SandboxPolicyError::HttpTransportError {
            message: format!("invalid HTTP status code '{code_str}'"),
        })?;

    // AG-35: Strict HTTP/1.1 header framing validation — reject malformed lines, conflicting
    // duplicate Content-Length / Transfer-Encoding / Location headers, and TE+CL smuggling.
    let mut headers = BTreeMap::new();
    let mut content_length_val: Option<usize> = None;
    let mut has_transfer_encoding = false;
    let mut is_chunked = false;
    let mut location_count = 0usize;

    for line in lines {
        if line.is_empty() {
            continue;
        }
        if line.starts_with(' ') || line.starts_with('\t') {
            return Err(SandboxPolicyError::HttpTransportError {
                message: "obsolete folded HTTP header line (obs-fold) rejected".into(),
            });
        }
        let Some((k, v)) = line.split_once(':') else {
            return Err(SandboxPolicyError::HttpTransportError {
                message: "malformed HTTP response header missing ':'".into(),
            });
        };
        let key = k.trim().to_ascii_lowercase();
        let val = v.trim().to_string();
        if key.is_empty() || !key.bytes().all(is_http_token_byte) {
            return Err(SandboxPolicyError::HttpTransportError {
                message: format!("invalid HTTP response header name '{key}'"),
            });
        }

        if key == "content-length" {
            for part in val.split(',') {
                let parsed = part.trim().parse::<usize>().map_err(|_| {
                    SandboxPolicyError::HttpTransportError {
                        message: format!("invalid Content-Length header '{val}'"),
                    }
                })?;
                if let Some(prev) = content_length_val {
                    if prev != parsed {
                        return Err(SandboxPolicyError::HttpTransportError {
                            message: "conflicting duplicate Content-Length headers".into(),
                        });
                    }
                } else {
                    content_length_val = Some(parsed);
                }
            }
        } else if key == "transfer-encoding" {
            if has_transfer_encoding {
                return Err(SandboxPolicyError::HttpTransportError {
                    message: "duplicate Transfer-Encoding headers rejected".into(),
                });
            }
            has_transfer_encoding = true;
            let tokens: Vec<String> = val
                .split(',')
                .map(|t| t.trim().to_ascii_lowercase())
                .filter(|t| !t.is_empty())
                .collect();
            if tokens.as_slice() == ["chunked"] {
                is_chunked = true;
            } else {
                return Err(SandboxPolicyError::HttpTransportError {
                    message: format!("unsupported or conflicting Transfer-Encoding '{val}'"),
                });
            }
        } else if key == "location" {
            location_count += 1;
            if location_count > 1 {
                return Err(SandboxPolicyError::HttpTransportError {
                    message: "duplicate Location headers in HTTP response rejected".into(),
                });
            }
        }

        headers.insert(key, val);
    }

    if has_transfer_encoding && content_length_val.is_some() {
        return Err(SandboxPolicyError::HttpTransportError {
            message: "conflicting Transfer-Encoding and Content-Length headers rejected".into(),
        });
    }

    // For 3xx redirects, skip reading body and return headers immediately so redirect allowlist
    // check runs prior to reading arbitrary redirect payload bytes.
    if matches!(status, 301..=303 | 307 | 308) {
        return Ok((status, headers, String::new()));
    }

    let initial_body_bytes = &raw_buf[header_end + 4..];

    let body_bytes = if is_chunked {
        // AG-35: Streaming O(N) chunked transfer-encoding decoder with bounded line/trailer caps.
        let mut decoder = ChunkedDecoder::new(max_response_bytes);
        decoder.feed(initial_body_bytes)?;
        while !decoder.is_done() {
            let step_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
            let _ = stream.set_read_timeout(Some(step_rem));
            let n = stream
                .read(&mut chunk)
                .map_err(|e| map_io_err(e, &url.canonical_host_port, timeout_ms))?;
            if n == 0 {
                return Err(SandboxPolicyError::HttpTransportError {
                    message: "unexpected EOF while decoding chunked HTTP body".into(),
                });
            }
            decoder.feed(&chunk[..n])?;
        }
        decoder.into_bytes()
    } else if let Some(expected_len) = content_length_val {
        if expected_len > max_response_bytes {
            return Err(SandboxPolicyError::ResponseTooLarge {
                bytes: expected_len,
                max_bytes: max_response_bytes,
            });
        }
        let mut out = Vec::with_capacity(expected_len);
        let take_initial = initial_body_bytes.len().min(expected_len);
        out.extend_from_slice(&initial_body_bytes[..take_initial]);
        while out.len() < expected_len {
            let step_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
            let _ = stream.set_read_timeout(Some(step_rem));
            let need = (expected_len - out.len()).min(chunk.len());
            let n = stream
                .read(&mut chunk[..need])
                .map_err(|e| map_io_err(e, &url.canonical_host_port, timeout_ms))?;
            if n == 0 {
                return Err(SandboxPolicyError::HttpTransportError {
                    message: format!(
                        "unexpected EOF: truncated HTTP body (received {} of {} Content-Length bytes)",
                        out.len(),
                        expected_len
                    ),
                });
            }
            out.extend_from_slice(&chunk[..n]);
        }
        out
    } else {
        if initial_body_bytes.len() > max_response_bytes {
            return Err(SandboxPolicyError::ResponseTooLarge {
                bytes: initial_body_bytes.len(),
                max_bytes: max_response_bytes,
            });
        }
        let mut out = initial_body_bytes.to_vec();
        loop {
            let step_rem = remaining_or_timeout(deadline, &url.canonical_host_port, timeout_ms)?;
            let _ = stream.set_read_timeout(Some(step_rem));
            let n = stream
                .read(&mut chunk)
                .map_err(|e| map_io_err(e, &url.canonical_host_port, timeout_ms))?;
            if n == 0 {
                break;
            }
            if out.len().saturating_add(n) > max_response_bytes {
                return Err(SandboxPolicyError::ResponseTooLarge {
                    bytes: out.len().saturating_add(n),
                    max_bytes: max_response_bytes,
                });
            }
            out.extend_from_slice(&chunk[..n]);
        }
        out
    };

    let body_str = String::from_utf8(body_bytes).map_err(|_| SandboxPolicyError::InvalidUtf8 {
        context: format!("HTTP response body from '{}'", url.canonical_host_port),
    })?;
    Ok((status, headers, body_str))
}

fn find_crlf_crlf(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n")
}

const MAX_CHUNK_SIZE_LINE_BYTES: usize = 4096;

enum ChunkedState {
    ReadSizeLine,
    ReadPayload { remaining: usize },
    ReadPayloadCr,
    ReadPayloadLf,
    ReadTrailerLineStart,
    ReadTrailerLineBody,
    ReadFinalLf,
    Done,
}

struct ChunkedDecoder {
    state: ChunkedState,
    max_response_bytes: usize,
    line_buf: Vec<u8>,
    trailer_bytes: usize,
    out: Vec<u8>,
}

impl ChunkedDecoder {
    fn new(max_response_bytes: usize) -> Self {
        Self {
            state: ChunkedState::ReadSizeLine,
            max_response_bytes,
            line_buf: Vec::new(),
            trailer_bytes: 0,
            out: Vec::new(),
        }
    }

    fn is_done(&self) -> bool {
        matches!(self.state, ChunkedState::Done)
    }

    fn into_bytes(self) -> Vec<u8> {
        self.out
    }

    fn feed(&mut self, mut input: &[u8]) -> Result<(), SandboxPolicyError> {
        while !input.is_empty() && !self.is_done() {
            match self.state {
                ChunkedState::ReadSizeLine => {
                    let b = input[0];
                    input = &input[1..];
                    self.line_buf.push(b);
                    if self.line_buf.len() > MAX_CHUNK_SIZE_LINE_BYTES {
                        return Err(SandboxPolicyError::HttpTransportError {
                            message: "chunk size line exceeds maximum length".into(),
                        });
                    }
                    if self.line_buf.ends_with(b"\r\n") {
                        let line_bytes = &self.line_buf[..self.line_buf.len() - 2];
                        let size_line = std::str::from_utf8(line_bytes).map_err(|_| {
                            SandboxPolicyError::HttpTransportError {
                                message: "non-UTF-8 chunk size line".into(),
                            }
                        })?;
                        let size_hex = size_line.split(';').next().unwrap_or("").trim();
                        if size_hex.is_empty() {
                            return Err(SandboxPolicyError::HttpTransportError {
                                message: "empty chunk size line".into(),
                            });
                        }
                        let chunk_len = usize::from_str_radix(size_hex, 16).map_err(|_| {
                            SandboxPolicyError::HttpTransportError {
                                message: format!("invalid chunk size '{size_hex}'"),
                            }
                        })?;
                        self.line_buf.clear();
                        if chunk_len == 0 {
                            self.state = ChunkedState::ReadTrailerLineStart;
                        } else {
                            let next_total = self.out.len().saturating_add(chunk_len);
                            if next_total > self.max_response_bytes {
                                return Err(SandboxPolicyError::ResponseTooLarge {
                                    bytes: next_total,
                                    max_bytes: self.max_response_bytes,
                                });
                            }
                            self.state = ChunkedState::ReadPayload {
                                remaining: chunk_len,
                            };
                        }
                    }
                }
                ChunkedState::ReadPayload { remaining } => {
                    let take = remaining.min(input.len());
                    self.out.extend_from_slice(&input[..take]);
                    input = &input[take..];
                    let left = remaining - take;
                    if left == 0 {
                        self.state = ChunkedState::ReadPayloadCr;
                    } else {
                        self.state = ChunkedState::ReadPayload { remaining: left };
                    }
                }
                ChunkedState::ReadPayloadCr => {
                    let b = input[0];
                    input = &input[1..];
                    if b != b'\r' {
                        return Err(SandboxPolicyError::HttpTransportError {
                            message: "missing CR terminator after chunk payload".into(),
                        });
                    }
                    self.state = ChunkedState::ReadPayloadLf;
                }
                ChunkedState::ReadPayloadLf => {
                    let b = input[0];
                    input = &input[1..];
                    if b != b'\n' {
                        return Err(SandboxPolicyError::HttpTransportError {
                            message: "missing LF terminator after chunk payload".into(),
                        });
                    }
                    self.state = ChunkedState::ReadSizeLine;
                }
                ChunkedState::ReadTrailerLineStart => {
                    let b = input[0];
                    input = &input[1..];
                    self.trailer_bytes = self.trailer_bytes.saturating_add(1);
                    if self.trailer_bytes > MAX_HTTP_HEADER_BYTES {
                        return Err(SandboxPolicyError::ResponseTooLarge {
                            bytes: self.trailer_bytes,
                            max_bytes: MAX_HTTP_HEADER_BYTES,
                        });
                    }
                    if b == b'\r' {
                        self.state = ChunkedState::ReadFinalLf;
                    } else {
                        self.line_buf.clear();
                        self.line_buf.push(b);
                        self.state = ChunkedState::ReadTrailerLineBody;
                    }
                }
                ChunkedState::ReadTrailerLineBody => {
                    let b = input[0];
                    input = &input[1..];
                    self.trailer_bytes = self.trailer_bytes.saturating_add(1);
                    if self.trailer_bytes > MAX_HTTP_HEADER_BYTES {
                        return Err(SandboxPolicyError::ResponseTooLarge {
                            bytes: self.trailer_bytes,
                            max_bytes: MAX_HTTP_HEADER_BYTES,
                        });
                    }
                    self.line_buf.push(b);
                    if self.line_buf.ends_with(b"\r\n") {
                        self.line_buf.clear();
                        self.state = ChunkedState::ReadTrailerLineStart;
                    }
                }
                ChunkedState::ReadFinalLf => {
                    let b = input[0];
                    input = &input[1..];
                    if b != b'\n' {
                        return Err(SandboxPolicyError::HttpTransportError {
                            message: "malformed chunked terminator missing final LF".into(),
                        });
                    }
                    self.state = ChunkedState::Done;
                }
                ChunkedState::Done => break,
            }
        }
        Ok(())
    }
}
