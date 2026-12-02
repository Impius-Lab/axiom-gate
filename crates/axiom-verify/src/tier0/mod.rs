#![forbid(unsafe_code)]

pub mod capability;
pub mod effect;
pub mod totality;

pub use capability::{
    CapabilityChecker, CapabilitySummary, CapabilityToken, FunctionCapabilityReport,
    StandardCapabilityChecker,
};
pub use effect::{
    is_v50_mem_slice_intrinsic, is_v50_pure_slice_intrinsic, is_v70_collection_intrinsic,
    is_v70_wasi_intrinsic, EffectChecker, EffectLabel, EffectRow, EffectSummary,
    FunctionEffectReport, StandardEffectChecker,
};
pub use totality::{
    FunctionTotalityReport, SmtTotalityChecker, TotalityChecker, TotalityStatus, TotalitySummary,
};

use crate::error::VerificationError;
use axiom_codec::wire::ast::WireModule;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tier0Report {
    pub status: String,
    pub effect_summary: EffectSummary,
    pub capability_summary: CapabilitySummary,
    pub totality_summary: TotalitySummary,
    pub total_duration_us: u64,
}

pub struct Tier0Checker {
    effect_checker: StandardEffectChecker,
    capability_checker: StandardCapabilityChecker,
    totality_checker: SmtTotalityChecker,
}

impl Default for Tier0Checker {
    fn default() -> Self {
        Self::new()
    }
}

impl Tier0Checker {
    pub fn new() -> Self {
        Self {
            effect_checker: StandardEffectChecker::new(),
            capability_checker: StandardCapabilityChecker::new(),
            totality_checker: SmtTotalityChecker::new(),
        }
    }

    pub fn with_z3_path(mut self, path: PathBuf) -> Self {
        self.totality_checker = self.totality_checker.with_z3_path(path);
        self
    }

    pub fn with_timeout_ms(mut self, timeout_ms: u64) -> Self {
        self.totality_checker = self.totality_checker.with_timeout_ms(timeout_ms);
        self
    }

    pub fn verify_module(
        &self,
        module: &WireModule,
        manifest_allowed_capabilities: Option<&[String]>,
    ) -> Result<Tier0Report, VerificationError> {
        let start = std::time::Instant::now();

        // Pass 1: Sound Row-Polymorphic Algebraic Effect Inference & Inclusion (< 5 ms)
        let effect_summary = self.effect_checker.check_effects(module)?;

        // Pass 2: Unforgeable Linear Capability Security & Authorization (< 1 ms)
        let capability_summary = self
            .capability_checker
            .check_capabilities(module, manifest_allowed_capabilities)?;

        // Pass 3: Pure Totality Obligations via Well-Founded Ranking Metrics (< 50 ms)
        let totality_summary = self.totality_checker.check_totality(module)?;

        Ok(Tier0Report {
            status: "PASSED".into(),
            effect_summary,
            capability_summary,
            totality_summary,
            total_duration_us: start.elapsed().as_micros() as u64,
        })
    }
}
