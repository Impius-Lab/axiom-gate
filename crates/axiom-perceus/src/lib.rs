#![forbid(unsafe_code)]
#![allow(clippy::result_large_err)]
#![allow(clippy::large_enum_variant)]

//! # `axiom-perceus`
//!
//! Static analysis and transformation passes implementing AXIOM's
//! **Universal Memory Calculus**:
//! 1. Scoped Linear Region Escape Analysis (`T-Region-Scope`, E0401/E0406)
//! 2. Lean 4 `@borrow` Parameter Inference (`T-Borrow-Abs`/`App`, E0404)
//! 3. Perceus FBIP Precise Reference Counting (`dup`/`drop`) & Constructor Reuse (`drop_reuse` -> `reuse`, E0405)
//! 4. Mutable Value Semantics (MVS) Law of Exclusivity Checker ($p_1 \perp p_2$, E0402/E0403)
//! 5. Unified 4-pass compilation pipeline runner (`run_memory_passes`)

pub mod borrow;
pub mod error;
pub mod exclusivity;
pub mod fbip;
pub mod pipeline;
pub mod region_escape;

pub use borrow::{infer_borrow_parameters, BorrowInference, BorrowSummary};
pub use error::{
    MemoryError, E0401_REGION_ESCAPE, E0402_EXCLUSIVITY_VIOLATION, E0403_IMMUTABLE_MUTATION,
    E0404_BORROW_VIOLATION, E0405_INVALID_REUSE, E0406_UNDEFINED_REGION, ERR_BORROW_VIOLATION,
    ERR_EXCLUSIVITY_VIOLATION, ERR_IMMUTABLE_MUTATION, ERR_INVALID_REUSE, ERR_REGION_ESCAPE,
    ERR_UNDEFINED_REGION,
};
pub use exclusivity::{
    builtin_slice_intrinsic_ret_type, check_mvs_exclusivity, is_imm_slice_type, is_mut_slice_type,
    is_mut_vec_type, is_owned_collection_type, is_param_mutable, is_slice_read_intrinsic,
    is_slice_set_intrinsic, is_slice_type, is_str_type, is_vec_mut_intrinsic,
    is_vec_read_intrinsic, is_vec_type, parse_slice_type, AccessKind, AccessRecord,
    ExclusivityChecker, ExclusivitySummary, PathRoot, ProjectionPath, ProjectionStep,
};
pub use fbip::{insert_perceus_dup_drop_and_reuse, FbipPass, FbipStats, LayoutTable, VarKind, VarLevel};
pub use pipeline::{run_memory_passes, MemoryPassSummary};
pub use region_escape::{check_region_escape, MemoryOrigin, RegionEscapePass, RegionEscapeSummary};
