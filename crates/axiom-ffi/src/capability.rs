#![forbid(unsafe_code)]

//! Capability enforcement and effect row gating (`CapFfiToken`, `FfiCapabilityGate`).
//!
//! Enforces AXIOM's Zero-Trust Capability Security Model:
//! 1. Static Tier 0 Effect Row Permission (`[ffi]` or `[ffi.<interface>]`).
//! 2. Runtime Possession of an authentic BLAKE3-sealed `CapFFI<"interface">` token.
//!
//! Unauthorized invocations fail immediately with `E0302_UNAUTHORIZED_CAPABILITY` (-32003)
//! prior to guest linear memory allocation or WebAssembly execution.

use std::collections::BTreeSet;
use std::sync::OnceLock;
use serde::{Deserialize, Serialize};

use crate::error::FfiError;

const TOKEN_DOMAIN_TAG: &[u8] = b"AXIOM_CAPABILITY_TOKEN_BLAKE3_KEYED_V2";

fn process_token_key() -> &'static [u8; 32] {
    static KEY: OnceLock<[u8; 32]> = OnceLock::new();
    KEY.get_or_init(|| {
        let mut key = [0u8; 32];
        getrandom::getrandom(&mut key)
            .expect("OS CSPRNG failure while initializing per-process CapFfiToken key");
        key
    })
}

fn compute_token_signature(interface: Option<&str>) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new_keyed(process_token_key());
    hasher.update(TOKEN_DOMAIN_TAG);
    match interface {
        Some(iface) => {
            hasher.update(&[1u8]);
            hasher.update(iface.as_bytes());
        }
        None => {
            hasher.update(&[0u8]);
        }
    }
    *hasher.finalize().as_bytes()
}

/// Unforgeable capability token authorizing execution of foreign interfaces.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CapFfiToken {
    /// Authorized interface name. `None` represents a wildcard token authorizing all interfaces.
    interface: Option<String>,
    /// BLAKE3 cryptographic authentication digest.
    signature: [u8; 32],
}

/// Alias for `CapFfiToken`.
pub type CapFfi = CapFfiToken;

impl CapFfiToken {
    /// Creates a verified capability token for a specific interface.
    pub fn new(interface: impl Into<String>) -> Self {
        let iface = interface.into();
        let signature = compute_token_signature(Some(&iface));
        Self {
            interface: Some(iface),
            signature,
        }
    }

    /// Creates a wildcard capability token authorizing any interface.
    pub fn wildcard() -> Self {
        let signature = compute_token_signature(None);
        Self {
            interface: None,
            signature,
        }
    }

    /// Returns the authorized interface name, if not wildcard.
    pub fn interface(&self) -> Option<&str> {
        self.interface.as_deref()
    }

    /// Validates the per-process keyed BLAKE3 cryptographic MAC of this token in constant time.
    pub fn is_valid(&self) -> bool {
        let expected = compute_token_signature(self.interface.as_deref());
        blake3::Hash::from_bytes(self.signature) == blake3::Hash::from_bytes(expected)
    }

    /// Checks if this token authorizes the requested interface.
    pub fn authorizes(&self, target_interface: &str) -> bool {
        if !self.is_valid() {
            return false;
        }
        match &self.interface {
            None => true,
            Some(iface) => iface == target_interface,
        }
    }

    /// Parse token from untrusted AXIOM surface/wire syntax string, e.g.:
    /// - `CapFFI<"math-oracle">`
    /// - `Cap<"ffi.math-oracle">`
    /// - `"math-oracle"`
    ///
    /// Rejects wildcard (`"*"`, `""`, `Cap<"ffi">`, `Cap<"ffi.*">`) strings so untrusted
    /// inputs can never mint ambient wildcard capabilities (`SWM-039`).
    pub fn parse(s: &str) -> Option<Self> {
        fn is_valid_interface_name(iface: &str) -> bool {
            !iface.is_empty()
                && iface != "*"
                && !iface.contains('*')
                && !iface.contains('"')
                && !iface.contains('<')
                && !iface.contains('>')
                && !iface.chars().any(|c| c.is_whitespace() || c.is_control())
        }

        let trimmed = s.trim();
        if let Some(inner) = trimmed.strip_prefix("CapFFI<").and_then(|r| r.strip_suffix('>')) {
            let iface = inner.trim().strip_prefix('"').and_then(|r| r.strip_suffix('"')).unwrap_or(inner.trim()).trim();
            if is_valid_interface_name(iface) {
                Some(Self::new(iface))
            } else {
                None
            }
        } else if let Some(inner) = trimmed.strip_prefix("Cap<").and_then(|r| r.strip_suffix('>')) {
            let iface = inner.trim().strip_prefix('"').and_then(|r| r.strip_suffix('"')).unwrap_or(inner.trim()).trim();
            let sub = iface.strip_prefix("ffi.")?;
            if is_valid_interface_name(sub) {
                Some(Self::new(sub))
            } else {
                None
            }
        } else if is_valid_interface_name(trimmed) {
            Some(Self::new(trimmed))
        } else {
            None
        }
    }

    /// Maps to the verification crate's `CapabilityToken`.
    pub fn to_verify_token(&self) -> axiom_verify::CapabilityToken {
        axiom_verify::CapabilityToken::Ffi(self.interface.clone())
    }
}

/// Dynamic capability and effect row enforcement gate.
#[derive(Debug, Clone, Default)]
pub struct FfiCapabilityGate {
    held_capabilities: BTreeSet<CapFfiToken>,
    declared_effects: BTreeSet<axiom_verify::EffectLabel>,
}

impl FfiCapabilityGate {
    /// Constructs a new gate with granted capability tokens and declared effect labels.
    pub fn new(
        capabilities: Vec<CapFfiToken>,
        effects: Vec<axiom_verify::EffectLabel>,
    ) -> Self {
        Self {
            held_capabilities: capabilities.into_iter().collect(),
            declared_effects: effects.into_iter().collect(),
        }
    }

    /// Constructs a gate from capabilities alone (effects permitted ambiently).
    pub fn from_capabilities(capabilities: Vec<CapFfiToken>) -> Self {
        Self {
            held_capabilities: capabilities.into_iter().collect(),
            declared_effects: BTreeSet::new(),
        }
    }

    /// Authorizes execution of an interface against held capabilities and declared effects.
    pub fn check_authorization(&self, interface: &str) -> Result<(), FfiError> {
        // 1. Verify Effect Row (if effects are explicitly tracked)
        if !self.declared_effects.is_empty() {
            let effect_permitted = self.declared_effects.iter().any(|eff| match eff {
                axiom_verify::EffectLabel::Ffi(None) => true,
                axiom_verify::EffectLabel::Ffi(Some(sub)) => sub == interface,
                _ => false,
            });

            if !effect_permitted {
                return Err(FfiError::MissingEffect {
                    interface: interface.to_string(),
                    required_effect: format!("ffi.{interface}"),
                });
            }
        }

        // 2. Verify Held Capability Token
        let cap_permitted = self
            .held_capabilities
            .iter()
            .any(|cap| cap.authorizes(interface));

        if !cap_permitted {
            return Err(FfiError::MissingCapability {
                interface: interface.to_string(),
                required_capability: format!("CapFFI<\"{interface}\">"),
            });
        }

        Ok(())
    }

    /// Alias for `check_authorization`.
    pub fn authorize_call(&self, interface: &str) -> Result<(), FfiError> {
        self.check_authorization(interface)
    }
}
