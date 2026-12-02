#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

/// Normative Human Trust Manifest Schema (spec/03 §3.1)
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct HumanTrustManifest {
    #[serde(rename = "@context")]
    pub context: String,
    pub manifest_id: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub module_hash: String,
    pub trust_tier: u8,
    pub max_gas_limit: u64,
    pub allowed_capabilities: Vec<String>,
    pub tcb_checker_version: String,
    pub author_public_key: String, // "ed25519:<64 hex characters>"
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource_bounds: Option<ResourceBounds>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub formal_invariants: Vec<FormalInvariant>,
    pub signature: String, // "ed25519:<128 hex characters>"
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ResourceBounds {
    pub max_memory_bytes: u64,
    pub max_stack_depth: u64,
    pub wall_clock_timeout_ms: u64,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct FormalInvariant {
    pub function_name: String,
    pub precondition: String,
    pub postcondition: String,
    pub required_tier: u8,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub triple_hash: String,
}
