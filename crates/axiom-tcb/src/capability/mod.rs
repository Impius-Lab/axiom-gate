#![forbid(unsafe_code)]

use crate::manifest::HumanTrustManifest;
use crate::TcbError;
use std::collections::HashSet;

#[inline]
fn is_valid_local_region_alloc(eff: &str) -> bool {
    let Some(inner) = eff.strip_prefix("alloc<").and_then(|s| s.strip_suffix('>')) else {
        return false;
    };
    !inner.is_empty() && inner.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Validates gas limits and static capability subset containment
pub fn check_capabilities_and_gas(
    module_gas: u64,
    observed_effects: &[String],
    manifest: &HumanTrustManifest,
) -> Result<(), TcbError> {
    // 1. Gas limit validation
    if module_gas > manifest.max_gas_limit {
        return Err(TcbError::GasLimitExceeded {
            claimed: module_gas,
            limit: manifest.max_gas_limit,
        });
    }

    // 2. Capability subset enforcement
    let allowed: HashSet<&str> = manifest
        .allowed_capabilities
        .iter()
        .map(|s| s.as_str())
        .collect();

    for eff in observed_effects {
        // Pure, local region memory effects, and fail do not require ambient capabilities
        if eff == "pure" || eff == "alloc" || is_valid_local_region_alloc(eff) || eff == "fail" {
            continue;
        }
        if !allowed.contains(eff.as_str()) {
            return Err(TcbError::CapabilityEscalation {
                unauthorized: eff.clone(),
            });
        }
    }

    Ok(())
}
