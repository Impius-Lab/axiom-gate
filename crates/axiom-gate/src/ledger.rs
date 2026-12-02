#![forbid(unsafe_code)]

//! Tamper-Evident BLAKE3 Hash-Chained, Ed25519-Signed Audit Ledger (`audit_ledger.jsonl`).

use std::fs::{self, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use axiom_tcb::canonicalize_json;
use serde::{Deserialize, Serialize};

use crate::crypto::{
    normalize_public_key, parse_json_value_no_duplicate_keys, resolve_trusted_pubkeys,
    verify_bytes, GateKeypair,
};
use crate::error::GateError;

/// Genesis `prev_receipt_hash` for `seq == 0`.
pub const GENESIS_PREV_HASH: &str =
    "blake3:0000000000000000000000000000000000000000000000000000000000000000";

const RECEIPT_BODY_DOMAIN: &[u8] = b"AXIOM_GATE_RECEIPT_BODY_V1:";
const RECEIPT_SIG_DOMAIN: &[u8] = b"AXIOM_GATE_RECEIPT_V1:";
const MAX_ARGS_PREVIEW_CHARS: usize = 160;

const SENSITIVE_KEY_MARKERS: &[&str] = &[
    "secret",
    "token",
    "password",
    "passwd",
    "api_key",
    "apikey",
    "auth",
    "bearer",
    "cookie",
    "credential",
    "private_key",
];

const SENSITIVE_VALUE_MARKERS: &[&str] = &[
    "sk_live_",
    "sk_test_",
    "rk_live_",
    "rk_test_",
    "sk-proj-",
    "sk-ant-",
    "sk-live-",
    "sk-test-",
    "github_pat_",
    "ghp_",
    "gho_",
    "ghu_",
    "ghs_",
    "ghr_",
    "xoxb-",
    "xoxp-",
    "xoxa-",
    "xoxr-",
    "AKIA",
    "ASIA",
    "AIza",
    "whsec_",
    "eyJ",
    "PRIVATE KEY",
];

const SENSITIVE_VALUE_MARKERS_CI: &[&str] = &["bearer ", "basic ", "private key"];

/// Cryptographically chained, Ed25519-signed execution receipt persisted to `audit_ledger.jsonl`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditReceipt {
    pub seq: u64,
    pub prev_receipt_hash: String,
    pub receipt_hash: String,
    pub timestamp_ms: u64,
    pub tool_name: String,
    pub manifest_id: String,
    pub module_blake3: String,
    pub caller_id: String,
    pub args_blake3: String,
    pub args_preview: String,
    pub verdict: String,
    #[serde(default)]
    pub failed_lock: Option<u8>,
    #[serde(default)]
    pub diagnostic_code: Option<String>,
    #[serde(default)]
    pub reason: Option<String>,
    #[serde(default)]
    pub secret_bindings_applied: Vec<String>,
    pub tcb_verify_us: u64,
    pub exec_ms: f64,
    pub fuel_consumed: u64,
    pub signer_public_key: String,
    pub signature: String,
}

/// Input parameters for appending a new receipt to `AuditLedger`.
#[derive(Debug, Clone)]
pub struct AuditReceiptInput {
    pub tool_name: String,
    pub manifest_id: String,
    pub module_blake3: String,
    pub caller_id: String,
    pub args_json: serde_json::Value,
    pub verdict: String,
    pub failed_lock: Option<u8>,
    pub diagnostic_code: Option<String>,
    pub reason: Option<String>,
    pub secret_bindings_applied: Vec<String>,
    pub tcb_verify_us: u64,
    pub exec_ms: f64,
    pub fuel_consumed: u64,
}

/// Offline cryptographic verification report over an entire `audit_ledger.jsonl` chain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LedgerVerificationReport {
    pub valid: bool,
    pub ledger_path: String,
    pub total_entries: usize,
    pub verified_entries: usize,
    pub allowed_count: usize,
    pub blocked_count: usize,
    pub head_hash: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_invalid_seq: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub failure_code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub failure_reason: Option<String>,
}

/// Computes `blake3:<64_lower_hex>` over RFC-8785 canonicalized argument JSON.
pub fn hash_args_json(args: &serde_json::Value) -> String {
    let bytes = canonicalize_json(args)
        .unwrap_or_else(|_| serde_json::to_vec(args).unwrap_or_default());
    format!("blake3:{}", blake3::hash(&bytes).to_hex())
}

/// Scrubs sensitive keys & credential prefixes from `args` and truncates safely to `<= 160` chars.
pub fn redact_args_preview(args: &serde_json::Value) -> String {
    let scrubbed = scrub_value(args);
    let compact = serde_json::to_string(&scrubbed).unwrap_or_else(|_| "{}".into());
    let char_count = compact.chars().count();
    if char_count <= MAX_ARGS_PREVIEW_CHARS {
        compact
    } else {
        let mut prefix: String = compact
            .chars()
            .take(MAX_ARGS_PREVIEW_CHARS.saturating_sub(3))
            .collect();
        prefix.push_str("...");
        prefix
    }
}

fn scrub_string_text(raw: &str) -> String {
    for marker in SENSITIVE_VALUE_MARKERS {
        if raw.contains(marker) {
            return "[REDACTED_CREDENTIAL]".to_string();
        }
    }
    let lower = raw.to_ascii_lowercase();
    for marker in SENSITIVE_VALUE_MARKERS_CI {
        if lower.contains(marker) {
            return "[REDACTED_CREDENTIAL]".to_string();
        }
    }
    raw.to_string()
}

fn scrub_value(val: &serde_json::Value) -> serde_json::Value {
    match val {
        serde_json::Value::Object(map) => {
            let mut out = serde_json::Map::with_capacity(map.len());
            for (k, v) in map {
                let lower = k.to_ascii_lowercase();
                if SENSITIVE_KEY_MARKERS.iter().any(|m| lower.contains(m)) {
                    out.insert(k.clone(), serde_json::Value::String("[REDACTED]".into()));
                } else {
                    out.insert(k.clone(), scrub_value(v));
                }
            }
            serde_json::Value::Object(out)
        }
        serde_json::Value::Array(arr) => {
            serde_json::Value::Array(arr.iter().map(scrub_value).collect())
        }
        serde_json::Value::String(s) => serde_json::Value::String(scrub_string_text(s)),
        other => other.clone(),
    }
}

/// Computes the deterministic BLAKE3 `receipt_hash` directly over a raw JSON value
/// (all fields except `receipt_hash` and `signature`).
pub fn compute_receipt_hash_from_value(raw_val: &serde_json::Value) -> Result<String, GateError> {
    let mut val = raw_val.clone();
    let obj = val.as_object_mut().ok_or_else(|| {
        GateError::LedgerError("AuditReceipt JSON root must be a JSON object".into())
    })?;
    obj.remove("receipt_hash");
    obj.remove("signature");
    let canonical = canonicalize_json(&val).map_err(|e| {
        GateError::LedgerError(format!("Failed canonicalizing AuditReceipt body: {e}"))
    })?;

    let mut hasher = blake3::Hasher::new();
    hasher.update(RECEIPT_BODY_DOMAIN);
    hasher.update(&canonical);
    Ok(format!("blake3:{}", hasher.finalize().to_hex()))
}

/// Computes the deterministic BLAKE3 `receipt_hash` over all receipt fields except `receipt_hash` and `signature`.
pub fn compute_receipt_hash(receipt: &AuditReceipt) -> Result<String, GateError> {
    let val = serde_json::to_value(receipt).map_err(|e| {
        GateError::LedgerError(format!("Failed serializing AuditReceipt for hashing: {e}"))
    })?;
    compute_receipt_hash_from_value(&val)
}

fn receipt_signature_message(receipt_hash: &str) -> Vec<u8> {
    let mut msg = Vec::with_capacity(RECEIPT_SIG_DOMAIN.len() + receipt_hash.len());
    msg.extend_from_slice(RECEIPT_SIG_DOMAIN);
    msg.extend_from_slice(receipt_hash.as_bytes());
    msg
}

fn now_epoch_ms() -> Result<u64, GateError> {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .map_err(|e| {
            GateError::LedgerError(format!(
                "System clock is before UNIX_EPOCH; refusing to sign audit receipt: {e}"
            ))
        })
}

fn scan_tail_state(content: &str, path: &Path) -> Result<(u64, String), GateError> {
    let mut next_seq = 0u64;
    let mut last_hash = GENESIS_PREV_HASH.to_string();
    for (idx, line) in content.lines().filter(|l| !l.trim().is_empty()).enumerate() {
        let raw_val = parse_json_value_no_duplicate_keys(line).map_err(|e| {
            GateError::LedgerError(format!(
                "Corrupted audit ledger '{}' at entry {idx}: {e}",
                path.display()
            ))
        })?;
        let rec: AuditReceipt = serde_json::from_value(raw_val).map_err(|e| {
            GateError::LedgerError(format!(
                "Corrupted audit ledger '{}' at entry {idx}: {e}",
                path.display()
            ))
        })?;
        next_seq = rec.seq.saturating_add(1);
        last_hash = rec.receipt_hash;
    }
    Ok((next_seq, last_hash))
}

/// Append-only tamper-evident audit ledger backed by a single JSONL file.
#[derive(Debug)]
pub struct AuditLedger {
    path: PathBuf,
    keypair: GateKeypair,
    next_seq: u64,
    last_hash: String,
}

impl AuditLedger {
    /// Opens an existing ledger (resuming from its tail sequence & receipt hash) or creates a new one.
    pub fn open(path: impl Into<PathBuf>, keypair: GateKeypair) -> Result<Self, GateError> {
        let path = path.into();
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    GateError::LedgerError(format!(
                        "Failed creating ledger directory '{}': {e}",
                        parent.display()
                    ))
                })?;
            }
        }

        let (next_seq, last_hash) = if path.is_file() {
            let content = fs::read_to_string(&path).map_err(|e| {
                GateError::LedgerError(format!(
                    "Failed reading existing audit ledger '{}': {e}",
                    path.display()
                ))
            })?;
            scan_tail_state(&content, &path)?
        } else {
            (0u64, GENESIS_PREV_HASH.to_string())
        };

        Ok(Self {
            path,
            keypair,
            next_seq,
            last_hash,
        })
    }

    /// Returns the filesystem path of this ledger file.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Returns the Ed25519 public key used to sign receipts in this ledger.
    pub fn signer_public_key(&self) -> String {
        self.keypair.public_key_string()
    }

    /// Acquires an exclusive OS file lock, synchronizes the tail hash, signs with Ed25519,
    /// atomically appends 1 JSONL receipt line, and calls `sync_data()`.
    pub fn append(&mut self, input: AuditReceiptInput) -> Result<AuditReceipt, GateError> {
        let rounded_exec_ms = if input.exec_ms.is_finite() && input.exec_ms >= 0.0 {
            (input.exec_ms * 1000.0).round() / 1000.0
        } else {
            0.0
        };

        let timestamp_ms = now_epoch_ms()?;
        let args_blake3 = hash_args_json(&input.args_json);
        let args_preview = redact_args_preview(&input.args_json);
        let safe_reason = input.reason.map(|r| scrub_string_text(&r));

        let mut file = OpenOptions::new()
            .read(true)
            .create(true)
            .append(true)
            .open(&self.path)
            .map_err(|e| {
                GateError::LedgerError(format!(
                    "Failed opening audit ledger '{}' for append: {e}",
                    self.path.display()
                ))
            })?;

        file.lock().map_err(|e| {
            GateError::LedgerError(format!(
                "Failed acquiring exclusive lock on audit ledger '{}': {e}",
                self.path.display()
            ))
        })?;

        let write_result = (|| -> Result<AuditReceipt, GateError> {
            // Re-sync tail state under the exclusive OS lock so multi-process writers never fork the chain.
            file.seek(SeekFrom::Start(0)).map_err(|e| {
                GateError::LedgerError(format!(
                    "Failed seeking audit ledger '{}': {e}",
                    self.path.display()
                ))
            })?;
            let mut existing = String::new();
            file.read_to_string(&mut existing).map_err(|e| {
                GateError::LedgerError(format!(
                    "Failed reading locked audit ledger '{}': {e}",
                    self.path.display()
                ))
            })?;
            let (locked_next_seq, locked_last_hash) = if existing.trim().is_empty() {
                (0u64, GENESIS_PREV_HASH.to_string())
            } else {
                scan_tail_state(&existing, &self.path)?
            };

            let mut receipt = AuditReceipt {
                seq: locked_next_seq,
                prev_receipt_hash: locked_last_hash,
                receipt_hash: String::new(),
                timestamp_ms,
                tool_name: input.tool_name,
                manifest_id: input.manifest_id,
                module_blake3: input.module_blake3,
                caller_id: input.caller_id,
                args_blake3,
                args_preview,
                verdict: input.verdict,
                failed_lock: input.failed_lock,
                diagnostic_code: input.diagnostic_code,
                reason: safe_reason,
                secret_bindings_applied: input.secret_bindings_applied,
                tcb_verify_us: input.tcb_verify_us,
                exec_ms: rounded_exec_ms,
                fuel_consumed: input.fuel_consumed,
                signer_public_key: self.keypair.public_key_string(),
                signature: String::new(),
            };

            let receipt_hash = compute_receipt_hash(&receipt)?;
            let sig_msg = receipt_signature_message(&receipt_hash);
            let signature = self.keypair.sign_bytes_prefixed(&sig_msg);
            receipt.receipt_hash = receipt_hash;
            receipt.signature = signature;

            let mut line = serde_json::to_string(&receipt).map_err(|e| {
                GateError::LedgerError(format!("Failed serializing AuditReceipt JSONL: {e}"))
            })?;
            line.push('\n');

            file.write_all(line.as_bytes()).map_err(|e| {
                GateError::LedgerError(format!(
                    "Failed writing receipt seq={} to '{}': {e}",
                    receipt.seq,
                    self.path.display()
                ))
            })?;
            file.flush().map_err(|e| {
                GateError::LedgerError(format!(
                    "Failed flushing audit ledger '{}': {e}",
                    self.path.display()
                ))
            })?;
            file.sync_data().map_err(|e| {
                GateError::LedgerError(format!(
                    "Failed syncing audit ledger '{}' to storage: {e}",
                    self.path.display()
                ))
            })?;

            self.next_seq = receipt.seq.saturating_add(1);
            self.last_hash = receipt.receipt_hash.clone();
            Ok(receipt)
        })();

        let _ = file.unlock();
        write_result
    }
}

/// Reads parsed `AuditReceipt` entries from `path` (if `limit` is `Some(n)`, returns the last `n`).
pub fn read_audit_entries(path: &Path, limit: Option<usize>) -> Result<Vec<AuditReceipt>, GateError> {
    if !path.is_file() {
        return Ok(Vec::new());
    }
    let content = fs::read_to_string(path).map_err(|e| {
        GateError::LedgerError(format!(
            "Failed reading audit ledger '{}': {e}",
            path.display()
        ))
    })?;
    let mut entries = Vec::new();
    for (idx, line) in content.lines().filter(|l| !l.trim().is_empty()).enumerate() {
        let raw_val = parse_json_value_no_duplicate_keys(line).map_err(|e| {
            GateError::LedgerError(format!(
                "Invalid JSONL receipt at index {idx} in '{}': {e}",
                path.display()
            ))
        })?;
        let rec: AuditReceipt = serde_json::from_value(raw_val).map_err(|e| {
            GateError::LedgerError(format!(
                "Invalid JSONL receipt at index {idx} in '{}': {e}",
                path.display()
            ))
        })?;
        entries.push(rec);
    }
    if let Some(lim) = limit {
        if entries.len() > lim {
            entries = entries.split_off(entries.len() - lim);
        }
    }
    Ok(entries)
}

/// Offline cryptographic verification of an entire `audit_ledger.jsonl` chain.
/// Fails closed when the ledger file does not exist (`LEDGER_NOT_FOUND`), rejects duplicate JSON
/// keys and unknown fields, rejects mixed `signer_public_key` chains, recomputes BLAKE3 over the
/// raw JSON object, and verifies strict Ed25519 signatures.
pub fn verify_audit_ledger(
    path: &Path,
    trusted_pubkeys: &[String],
) -> Result<LedgerVerificationReport, GateError> {
    verify_audit_ledger_with_options(path, trusted_pubkeys, None, None)
}

/// Offline cryptographic verification of `audit_ledger.jsonl` with optional out-of-band tip pinning
/// (`expected_head`) and minimum entry count (`min_entries`) to detect tail/full truncation.
pub fn verify_audit_ledger_with_options(
    path: &Path,
    trusted_pubkeys: &[String],
    expected_head: Option<&str>,
    min_entries: Option<usize>,
) -> Result<LedgerVerificationReport, GateError> {
    if !path.exists() || !path.is_file() {
        return Ok(LedgerVerificationReport {
            valid: false,
            ledger_path: path.display().to_string(),
            total_entries: 0,
            verified_entries: 0,
            allowed_count: 0,
            blocked_count: 0,
            head_hash: GENESIS_PREV_HASH.to_string(),
            first_invalid_seq: None,
            failure_code: Some("LEDGER_NOT_FOUND".into()),
            failure_reason: Some(format!(
                "Audit ledger file '{}' does not exist",
                path.display()
            )),
        });
    }

    let normalized_trusted = resolve_trusted_pubkeys(trusted_pubkeys)?;

    let content = fs::read_to_string(path).map_err(|e| {
        GateError::LedgerError(format!(
            "Failed reading audit ledger '{}': {e}",
            path.display()
        ))
    })?;
    let lines: Vec<&str> = content.lines().filter(|l| !l.trim().is_empty()).collect();
    let total_entries = lines.len();

    let mut expected_prev = GENESIS_PREV_HASH.to_string();
    let mut verified_entries = 0usize;
    let mut allowed_count = 0usize;
    let mut blocked_count = 0usize;
    let mut chain_signer: Option<String> = None;

    for (idx, line) in lines.iter().enumerate() {
        let expected_seq = idx as u64;
        let raw_val = match parse_json_value_no_duplicate_keys(line) {
            Ok(v) => v,
            Err(e) => {
                return Ok(LedgerVerificationReport {
                    valid: false,
                    ledger_path: path.display().to_string(),
                    total_entries,
                    verified_entries,
                    allowed_count,
                    blocked_count,
                    head_hash: expected_prev,
                    first_invalid_seq: Some(expected_seq),
                    failure_code: Some("CHAIN_CORRUPT_JSON".into()),
                    failure_reason: Some(format!("Malformed receipt JSON at line {idx}: {e}")),
                });
            }
        };
        let receipt: AuditReceipt = match serde_json::from_value(raw_val.clone()) {
            Ok(r) => r,
            Err(e) => {
                return Ok(LedgerVerificationReport {
                    valid: false,
                    ledger_path: path.display().to_string(),
                    total_entries,
                    verified_entries,
                    allowed_count,
                    blocked_count,
                    head_hash: expected_prev,
                    first_invalid_seq: Some(expected_seq),
                    failure_code: Some("CHAIN_CORRUPT_JSON".into()),
                    failure_reason: Some(format!("Malformed receipt JSON at line {idx}: {e}")),
                });
            }
        };

        if receipt.seq != expected_seq {
            return Ok(LedgerVerificationReport {
                valid: false,
                ledger_path: path.display().to_string(),
                total_entries,
                verified_entries,
                allowed_count,
                blocked_count,
                head_hash: expected_prev,
                first_invalid_seq: Some(expected_seq),
                failure_code: Some("CHAIN_SEQUENCE_GAP".into()),
                failure_reason: Some(format!(
                    "Expected seq={expected_seq}, found seq={}",
                    receipt.seq
                )),
            });
        }

        if receipt.prev_receipt_hash != expected_prev {
            return Ok(LedgerVerificationReport {
                valid: false,
                ledger_path: path.display().to_string(),
                total_entries,
                verified_entries,
                allowed_count,
                blocked_count,
                head_hash: expected_prev.clone(),
                first_invalid_seq: Some(expected_seq),
                failure_code: Some("CHAIN_TAMPERED".into()),
                failure_reason: Some(format!(
                    "prev_receipt_hash mismatch at seq={expected_seq}: expected '{expected_prev}', found '{}'",
                    receipt.prev_receipt_hash
                )),
            });
        }

        let recomputed = compute_receipt_hash_from_value(&raw_val)?;
        if recomputed != receipt.receipt_hash {
            return Ok(LedgerVerificationReport {
                valid: false,
                ledger_path: path.display().to_string(),
                total_entries,
                verified_entries,
                allowed_count,
                blocked_count,
                head_hash: expected_prev,
                first_invalid_seq: Some(expected_seq),
                failure_code: Some("CHAIN_TAMPERED".into()),
                failure_reason: Some(format!(
                    "BLAKE3 receipt_hash mismatch at seq={expected_seq}: recomputed '{recomputed}', claimed '{}'",
                    receipt.receipt_hash
                )),
            });
        }

        let signer_norm = match normalize_public_key(&receipt.signer_public_key) {
            Ok(pk) => pk,
            Err(e) => {
                return Ok(LedgerVerificationReport {
                    valid: false,
                    ledger_path: path.display().to_string(),
                    total_entries,
                    verified_entries,
                    allowed_count,
                    blocked_count,
                    head_hash: expected_prev,
                    first_invalid_seq: Some(expected_seq),
                    failure_code: Some("INVALID_SIGNER_KEY".into()),
                    failure_reason: Some(format!(
                        "Invalid signer_public_key at seq={expected_seq}: {e}"
                    )),
                });
            }
        };

        if let Some(ref first_signer) = chain_signer {
            if first_signer != &signer_norm {
                return Ok(LedgerVerificationReport {
                    valid: false,
                    ledger_path: path.display().to_string(),
                    total_entries,
                    verified_entries,
                    allowed_count,
                    blocked_count,
                    head_hash: expected_prev,
                    first_invalid_seq: Some(expected_seq),
                    failure_code: Some("MIXED_SIGNER_CHAIN".into()),
                    failure_reason: Some(format!(
                        "Receipt seq={expected_seq} signer '{signer_norm}' does not match chain signer '{first_signer}'"
                    )),
                });
            }
        } else {
            chain_signer = Some(signer_norm.clone());
        }

        if !normalized_trusted.is_empty() && !normalized_trusted.contains(&signer_norm) {
            return Ok(LedgerVerificationReport {
                valid: false,
                ledger_path: path.display().to_string(),
                total_entries,
                verified_entries,
                allowed_count,
                blocked_count,
                head_hash: expected_prev,
                first_invalid_seq: Some(expected_seq),
                failure_code: Some("UNTRUSTED_SIGNER".into()),
                failure_reason: Some(format!(
                    "Receipt seq={expected_seq} signed by untrusted key '{signer_norm}'"
                )),
            });
        }

        let sig_msg = receipt_signature_message(&receipt.receipt_hash);
        if verify_bytes(&signer_norm, &sig_msg, &receipt.signature).is_err() {
            return Ok(LedgerVerificationReport {
                valid: false,
                ledger_path: path.display().to_string(),
                total_entries,
                verified_entries,
                allowed_count,
                blocked_count,
                head_hash: expected_prev,
                first_invalid_seq: Some(expected_seq),
                failure_code: Some("INVALID_SIGNATURE".into()),
                failure_reason: Some(format!(
                    "Ed25519 signature verification failed at seq={expected_seq}"
                )),
            });
        }

        if receipt.verdict == "ALLOWED" {
            allowed_count += 1;
        } else {
            blocked_count += 1;
        }
        verified_entries += 1;
        expected_prev = receipt.receipt_hash;
    }

    if let Some(min_req) = min_entries {
        if verified_entries < min_req {
            return Ok(LedgerVerificationReport {
                valid: false,
                ledger_path: path.display().to_string(),
                total_entries,
                verified_entries,
                allowed_count,
                blocked_count,
                head_hash: expected_prev,
                first_invalid_seq: None,
                failure_code: Some("MIN_ENTRIES_NOT_MET".into()),
                failure_reason: Some(format!(
                    "Audit ledger contains {verified_entries} verified entry(ies), fewer than required --min-entries {min_req} (possible tail truncation)"
                )),
            });
        }
    }

    if let Some(exp_head) = expected_head.map(str::trim).filter(|s| !s.is_empty()) {
        if !expected_prev.eq_ignore_ascii_case(exp_head) {
            return Ok(LedgerVerificationReport {
                valid: false,
                ledger_path: path.display().to_string(),
                total_entries,
                verified_entries,
                allowed_count,
                blocked_count,
                head_hash: expected_prev.clone(),
                first_invalid_seq: None,
                failure_code: Some("HEAD_HASH_MISMATCH".into()),
                failure_reason: Some(format!(
                    "Ledger head hash '{expected_prev}' does not match pinned --expected-head '{exp_head}' (possible tail truncation or rollback)"
                )),
            });
        }
    }

    Ok(LedgerVerificationReport {
        valid: true,
        ledger_path: path.display().to_string(),
        total_entries,
        verified_entries,
        allowed_count,
        blocked_count,
        head_hash: expected_prev,
        first_invalid_seq: None,
        failure_code: None,
        failure_reason: None,
    })
}

/// Exports a signed compliance bundle as pretty-printed machine-readable JSON.
pub fn export_compliance_json(
    report: &LedgerVerificationReport,
    entries: &[AuditReceipt],
) -> Result<String, GateError> {
    let generated_at_ms = now_epoch_ms().unwrap_or(0);
    let doc = serde_json::json!({
        "schema_version": "axiom-gate-compliance/v1",
        "generated_at_ms": generated_at_ms,
        "verification": report,
        "entries": entries,
    });
    serde_json::to_string_pretty(&doc).map_err(|e| {
        GateError::LedgerError(format!("Failed serializing compliance JSON report: {e}"))
    })
}

fn escape_html(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
    out
}

/// Exports a standalone printable archival compliance report ("Swiss Cryptographic Ledger" styling).
pub fn export_compliance_html(
    report: &LedgerVerificationReport,
    entries: &[AuditReceipt],
) -> String {
    let seal_class = if report.valid { "seal-ok" } else { "seal-fail" };
    let seal_text = if report.valid {
        "CHAIN VERIFIED — INTACT"
    } else {
        "INTEGRITY FAILURE — TAMPERING DETECTED"
    };

    let mut rows = String::new();
    for rec in entries {
        let verdict_cls = if rec.verdict == "ALLOWED" {
            "badge-ok"
        } else {
            "badge-blk"
        };
        let lock_str = rec
            .failed_lock
            .map(|l| format!("Lock {l}"))
            .unwrap_or_else(|| "All 6 Passed".into());
        let code_str = rec.diagnostic_code.as_deref().unwrap_or("OK");
        let short_hash: String = rec.receipt_hash.chars().take(24).collect();
        rows.push_str(&format!(
            "<tr><td class=\"mono\">#{}</td><td class=\"mono\">{}</td><td><strong>{}</strong></td><td><span class=\"badge {}\">{}</span></td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{:.2} ms</td><td class=\"mono\">{}...</td></tr>\n",
            rec.seq,
            rec.timestamp_ms,
            escape_html(&rec.tool_name),
            verdict_cls,
            escape_html(&rec.verdict),
            escape_html(&lock_str),
            escape_html(code_str),
            rec.exec_ms,
            escape_html(&short_hash),
        ));
    }

    format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>AXIOM Gate Cryptographic Compliance Ledger</title>
<style>
  body {{ background: #F6F3EC; color: #17191A; font-family: Georgia, "Times New Roman", serif; margin: 0; padding: 32px; }}
  .sheet {{ max-width: 1100px; margin: 0 auto; background: #FFFDF8; border: 1px solid #C9B99A; padding: 32px; }}
  .header {{ display: flex; justify-content: space-between; align-items: baseline; border-bottom: 2px solid #17191A; padding-bottom: 16px; margin-bottom: 24px; flex-wrap: wrap; gap: 12px; }}
  h1 {{ margin: 0; font-size: 24px; letter-spacing: 0.02em; }}
  .seal-ok {{ background: #14634A; color: #F6F3EC; padding: 6px 12px; font-family: monospace; font-size: 12px; font-weight: bold; }}
  .seal-fail {{ background: #B83227; color: #F6F3EC; padding: 6px 12px; font-family: monospace; font-size: 12px; font-weight: bold; }}
  .metrics {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(180px, 1fr)); gap: 12px; margin-bottom: 24px; }}
  .card {{ background: #EDE8DC; border: 1px solid #C9B99A; padding: 14px; }}
  .label {{ font-family: sans-serif; font-size: 11px; text-transform: uppercase; letter-spacing: 0.08em; color: #52575C; }}
  .value {{ font-family: monospace; font-size: 18px; margin-top: 6px; font-weight: bold; }}
  .mono {{ font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 12px; }}
  table {{ width: 100%; border-collapse: collapse; margin-top: 16px; }}
  th, td {{ text-align: left; padding: 10px 8px; border-bottom: 1px solid #D8CEBA; }}
  th {{ font-family: sans-serif; font-size: 11px; text-transform: uppercase; letter-spacing: 0.06em; background: #EDE8DC; }}
  .badge {{ font-family: monospace; font-size: 11px; padding: 3px 7px; font-weight: bold; }}
  .badge-ok {{ background: #E3F2EC; color: #14634A; border: 1px solid #14634A; }}
  .badge-blk {{ background: #FCEAEA; color: #B83227; border: 1px solid #B83227; }}
  .head {{ word-break: break-all; background: #EDE8DC; padding: 10px 12px; border: 1px solid #C9B99A; margin-bottom: 18px; }}
</style>
</head>
<body>
<div class="sheet">
  <div class="header">
    <div>
      <h1>AXIOM Gate — Cryptographic Audit Compliance Ledger</h1>
      <div class="mono" style="margin-top:4px;color:#52575C;">Ledger: {}</div>
    </div>
    <div class="{}">{}</div>
  </div>
  <div class="metrics">
    <div class="card"><div class="label">Total Entries</div><div class="value">{}</div></div>
    <div class="card"><div class="label">Verified Entries</div><div class="value">{}</div></div>
    <div class="card"><div class="label">Allowed Calls</div><div class="value">{}</div></div>
    <div class="card"><div class="label">Blocked Calls</div><div class="value">{}</div></div>
  </div>
  <div class="head"><span class="label">Chain Head BLAKE3 Digest:</span><div class="mono" style="margin-top:4px;">{}</div></div>
  <table>
    <thead>
      <tr><th>Seq</th><th>Timestamp (ms)</th><th>Tool</th><th>Verdict</th><th>Gate Lock</th><th>Diagnostic</th><th>Exec</th><th>Receipt Hash</th></tr>
    </thead>
    <tbody>
      {}
    </tbody>
  </table>
</div>
</body>
</html>
"#,
        escape_html(&report.ledger_path),
        seal_class,
        seal_text,
        report.total_entries,
        report.verified_entries,
        report.allowed_count,
        report.blocked_count,
        escape_html(&report.head_hash),
        rows
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_audit_ledger_hash_chain_and_single_byte_tamper_detection() {
        let kp = GateKeypair::from_seed([0x55u8; 32]);
        let other_kp = GateKeypair::from_seed([0x66u8; 32]);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "axiom_gate_ledger_test_{}_{nanos}.jsonl",
            std::process::id()
        ));

        // Missing ledger file MUST return valid: false (LEDGER_NOT_FOUND)
        let missing = verify_audit_ledger(&path, &[]).expect("verify missing");
        assert!(!missing.valid);
        assert_eq!(missing.failure_code.as_deref(), Some("LEDGER_NOT_FOUND"));

        let mut ledger = AuditLedger::open(&path, kp.clone()).expect("open ledger");
        let r0 = ledger
            .append(AuditReceiptInput {
                tool_name: "secret_safe_reader".into(),
                manifest_id: "man_001".into(),
                module_blake3: format!("blake3:{}", "a".repeat(64)),
                caller_id: "mcp:claude".into(),
                args_json: serde_json::json!({
                    "path": "notes.txt",
                    "api_key": "sk_live_SHOULD_NEVER_APPEAR",
                    "note": "bearer super_secret_xyz",
                    "pat": "github_pat_1234567890"
                }),
                verdict: "ALLOWED".into(),
                failed_lock: None,
                diagnostic_code: None,
                reason: None,
                secret_bindings_applied: vec!["Authorization via env:STRIPE_API_KEY".into()],
                tcb_verify_us: 142,
                exec_ms: 1.23456,
                fuel_consumed: 4200,
            })
            .expect("append r0");
        assert_eq!(r0.seq, 0);
        assert_eq!(r0.prev_receipt_hash, GENESIS_PREV_HASH);
        assert!(!r0.args_preview.contains("sk_live_"));
        assert!(!r0.args_preview.contains("super_secret_xyz"));
        assert!(!r0.args_preview.contains("github_pat_"));
        assert!(r0.args_preview.len() <= MAX_ARGS_PREVIEW_CHARS);

        let r1 = ledger
            .append(AuditReceiptInput {
                tool_name: "capped_refund_guard".into(),
                manifest_id: "man_002".into(),
                module_blake3: format!("blake3:{}", "b".repeat(64)),
                caller_id: "mcp:claude".into(),
                args_json: serde_json::json!({"amount_cents": 9_999_900}),
                verdict: "BLOCKED".into(),
                failed_lock: Some(5),
                diagnostic_code: Some("E0201_CONTRACT_POLICY_BLOCKED".into()),
                reason: Some("Refund amount exceeds Z3-proven ceiling".into()),
                secret_bindings_applied: Vec::new(),
                tcb_verify_us: 130,
                exec_ms: 0.85,
                fuel_consumed: 1100,
            })
            .expect("append r1");
        assert_eq!(r1.seq, 1);
        assert_eq!(r1.prev_receipt_hash, r0.receipt_hash);

        // Intact chain passes (including expected_head + min_entries)
        let rep = verify_audit_ledger_with_options(
            &path,
            &[kp.public_key_string()],
            Some(&r1.receipt_hash),
            Some(2),
        )
        .expect("verify intact");
        assert!(rep.valid);
        assert_eq!(rep.total_entries, 2);
        assert_eq!(rep.verified_entries, 2);
        assert_eq!(rep.allowed_count, 1);
        assert_eq!(rep.blocked_count, 1);
        assert_eq!(rep.head_hash, r1.receipt_hash);

        // Mismatched expected_head or unmet min_entries fails closed
        let bad_head = verify_audit_ledger_with_options(
            &path,
            &[kp.public_key_string()],
            Some(&r0.receipt_hash),
            None,
        )
        .unwrap();
        assert!(!bad_head.valid);
        assert_eq!(bad_head.failure_code.as_deref(), Some("HEAD_HASH_MISMATCH"));

        let bad_min =
            verify_audit_ledger_with_options(&path, &[kp.public_key_string()], None, Some(3))
                .unwrap();
        assert!(!bad_min.valid);
        assert_eq!(bad_min.failure_code.as_deref(), Some("MIN_ENTRIES_NOT_MET"));

        // Compliance HTML & JSON exports work cleanly
        let entries = read_audit_entries(&path, None).unwrap();
        let html = export_compliance_html(&rep, &entries);
        assert!(html.contains("CHAIN VERIFIED"));
        assert!(html.contains("capped_refund_guard"));
        let json_out = export_compliance_json(&rep, &entries).unwrap();
        assert!(json_out.contains("axiom-gate-compliance/v1"));

        // Appending a 3rd entry signed by a DIFFERENT key -> MIXED_SIGNER_CHAIN rejected!
        let mixed_path = std::env::temp_dir().join(format!(
            "axiom_gate_ledger_mixed_{}_{nanos}.jsonl",
            std::process::id()
        ));
        fs::copy(&path, &mixed_path).unwrap();
        let mut mixed_ledger = AuditLedger::open(&mixed_path, other_kp).expect("open mixed");
        let _ = mixed_ledger
            .append(AuditReceiptInput {
                tool_name: "secret_safe_reader".into(),
                manifest_id: "man_003".into(),
                module_blake3: format!("blake3:{}", "c".repeat(64)),
                caller_id: "mcp:claude".into(),
                args_json: serde_json::json!({}),
                verdict: "ALLOWED".into(),
                failed_lock: None,
                diagnostic_code: None,
                reason: None,
                secret_bindings_applied: Vec::new(),
                tcb_verify_us: 100,
                exec_ms: 0.5,
                fuel_consumed: 100,
            })
            .expect("append mixed");
        let mixed_rep = verify_audit_ledger(&mixed_path, &[]).unwrap();
        assert!(!mixed_rep.valid);
        assert_eq!(mixed_rep.failure_code.as_deref(), Some("MIXED_SIGNER_CHAIN"));
        let _ = fs::remove_file(&mixed_path);

        // Flip 1 character in historical entry 0 -> MUST fail!
        let orig = fs::read_to_string(&path).unwrap();
        let mutated = orig.replacen("ALLOWED", "ALLOWEE", 1);
        assert_ne!(orig, mutated);
        fs::write(&path, mutated).unwrap();

        let bad = verify_audit_ledger(&path, &[kp.public_key_string()]).expect("verify tampered");
        assert!(!bad.valid);
        assert_eq!(bad.first_invalid_seq, Some(0));
        assert_eq!(bad.failure_code.as_deref(), Some("CHAIN_TAMPERED"));

        let _ = fs::remove_file(&path);
    }
}
