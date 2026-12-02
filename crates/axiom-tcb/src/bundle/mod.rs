#![forbid(unsafe_code)]

use crate::lf::syntax::Term;
use crate::manifest::HumanTrustManifest;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct CertificateBundle {
    pub wire_module: WireModuleSummary,
    pub manifest: HumanTrustManifest,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof: Option<ProofCertificate>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proofs: Vec<ProofCertificate>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct WireModuleSummary {
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub module_hash: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub module_bytes_hex: Option<String>,
    pub observed_effects: Vec<String>,
    pub claimed_gas: u64,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificate {
    pub target_function: String,
    pub precondition: Term,
    pub program_term: Term,
    pub postcondition: Term,
    pub proof_term: Term,
}
