#![forbid(unsafe_code)]

//! Milestone P2-M3a: Unified Static Memory Compilation Pipeline
//! Runs Passes 1 through 4 in strict topological order:
//! 1. Scoped Linear Region Escape Analysis (`T-Region-Scope`, E0401/E0406)
//! 2. Lean 4 `@borrow` Parameter Inference (`T-Borrow-Abs`/`App`)
//! 3. Perceus FBIP Precise Reference Counting (`dup`/`drop`) & Constructor Reuse (`drop_reuse` -> `reuse`)
//! 4. Mutable Value Semantics (MVS) Law of Exclusivity Checker (E0402/E0403)

use crate::error::MemoryError;
use crate::exclusivity::check_mvs_exclusivity;
use axiom_codec::wire::ast::WireModule;
use serde::{Deserialize, Serialize};

/// Comprehensive telemetry and statistics across all four memory passes
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemoryPassSummary {
    pub module_hash: [u8; 32],
    pub regions_checked: usize,
    pub borrows_inferred: usize,
    pub dups_inserted: usize,
    pub drops_inserted: usize,
    pub reuse_pairs_formed: usize,
    pub exclusivity_checks_passed: usize,
    pub call_sites_verified: usize,
    pub assign_muts_verified: usize,
    pub disjoint_projections_allowed: usize,
}

/// Executes the full 4-pass zero-GC memory compilation pipeline
pub fn run_memory_passes(module: &mut WireModule) -> Result<MemoryPassSummary, MemoryError> {
    // -------------------------------------------------------------------------
    // Pass 1: Scoped Linear Region Escape Check (T-Region-Scope, E0401)
    // -------------------------------------------------------------------------
    let region_summary = crate::region_escape::check_region_escape(module)?;

    // -------------------------------------------------------------------------
    // Pass 2: Lean 4 @borrow Parameter Inference (T-Borrow-Abs / App)
    // -------------------------------------------------------------------------
    let borrow_summary = crate::borrow::infer_borrow_parameters(module)?;

    // -------------------------------------------------------------------------
    // Pass 4: Mutable Value Semantics Law of Exclusivity Checker (E0402 / E0403)
    // Runs before Pass 3 lowering so argument expressions are clean projection paths
    // -------------------------------------------------------------------------
    let exclusivity_summary = check_mvs_exclusivity(module)?;

    // -------------------------------------------------------------------------
    // Pass 3: Perceus Reference Counting & FBIP Constructor Reuse Specialization
    // -------------------------------------------------------------------------
    let fbip_stats = crate::fbip::insert_perceus_dup_drop_and_reuse(module)?;

    let exclusivity_checks_passed = exclusivity_summary.call_sites_verified
        + exclusivity_summary.assign_muts_verified
        + exclusivity_summary.disjoint_projections_allowed;

    Ok(MemoryPassSummary {
        module_hash: module.hash,
        regions_checked: region_summary.regions_checked,
        borrows_inferred: borrow_summary.total_borrows_inferred,
        dups_inserted: fbip_stats.dups_inserted,
        drops_inserted: fbip_stats.drops_inserted,
        reuse_pairs_formed: fbip_stats.reuse_pairs_formed,
        exclusivity_checks_passed,
        call_sites_verified: exclusivity_summary.call_sites_verified,
        assign_muts_verified: exclusivity_summary.assign_muts_verified,
        disjoint_projections_allowed: exclusivity_summary.disjoint_projections_allowed,
    })
}
