#![forbid(unsafe_code)]

//! AXIOM Frontier Modular Domain Dialects
//!
//! Implements domain-specific intermediate representations outside the trusted
//! core RVSDG calculus (`spec/01`, `research/08`):
//! - `tensor.verified`: Static SMT-verified shape algebra and dense evaluation.
//! - `autodiff`: Zero-tape source-to-source automatic differentiation.
//! - `agent.prob`: Native probabilistic distributions and MCMC inference.
//! - `resource`: Linear gas tokens and deterministic execution timeouts.
//! - `inet.parallel`: Lafont interaction nets with lock-free parallel wave reduction.
//! - `hw.spatial`: Structural datapath and Calyx/SystemVerilog hardware synthesis.

pub mod autodiff;
pub mod hw_spatial;
pub mod inet;
pub mod prob;
pub mod resource;
pub mod tensor;

pub use autodiff::{
    eval_dual_wire_expr, eval_dual_wire_func, eval_scalar_wire_expr, eval_scalar_wire_func,
    vjp_linear_2d, vjp_matmul_2d, vjp_rms_norm_last_dim, vjp_scaled_dot_product_attention,
    vjp_softmax_last_dim, vjp_swiglu, AdDualFunc, AdError, FiniteDifferenceVerifier, ForwardModeAd,
    LinearGradients, NumericalVerificationReport, ReverseModeAd,
};
pub use hw_spatial::{
    AluOp, HwAlu, HwError, HwPort, HwReg, HwType, PipelineStage, PortDirection, RtlSimulator,
    Signal, SpatialCircuit, StageOp,
};
pub use inet::{
    ActivePair, AgentKind, AgentNode, InetError, InetGraph, NodeId, Port, ReductionReport,
    RewriteDelta, RootTarget, WireEndpoint,
};
pub use prob::{
    BernoulliDist, McmcResult, MetropolisHastingsMcmc, NormalDist, ProbError, RngToken,
    UniformDist,
};
pub use resource::{GasToken, ResourceTrap, VirtualTimeoutGuard, WallTimeoutGuard};
pub use tensor::{
    verify_shapes, DenseTensor, DimConstraint, DimExpr, ElemKind, EvalError, ShapeError,
    ShapeMismatch, ShapeObligationSummary, ShapeVerifier, TensorKernel, TensorOp,
    VerifiedShapeReport, VerifiedTensorType,
};
