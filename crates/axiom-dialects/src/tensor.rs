#![forbid(unsafe_code)]

//! Milestone P3-W1A: Static SMT-Verified Tensor Dialect (`tensor.verified`)
//! Implements FEAT-P3-07 (symbolic shape algebra & SMT verification in < 10 ms SLA)
//! and FEAT-P3-08 (pure safe-Rust DenseTensor 2D/3D MatMul, Transpose, Softmax, Attention).

use axiom_verify::tier1::smt::{SmtError, SmtValue, SmtVerdict, Z3Config, Z3ProcessDriver};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Symbolic dimension expression representing tensor dimensions at compile time.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DimExpr {
    Lit(u64),
    Sym(String),
    Add(Box<DimExpr>, Box<DimExpr>),
    Mul(Box<DimExpr>, Box<DimExpr>),
    Div(Box<DimExpr>, Box<DimExpr>),
    Mod(Box<DimExpr>, Box<DimExpr>),
    Max(Box<DimExpr>, Box<DimExpr>),
}

#[allow(clippy::should_implement_trait)]
impl DimExpr {
    pub fn lit(n: u64) -> Self {
        Self::Lit(n)
    }

    pub fn sym(s: impl Into<String>) -> Self {
        Self::Sym(s.into())
    }

    pub fn add(lhs: Self, rhs: Self) -> Self {
        Self::Add(Box::new(lhs), Box::new(rhs))
    }

    pub fn mul(lhs: Self, rhs: Self) -> Self {
        Self::Mul(Box::new(lhs), Box::new(rhs))
    }

    pub fn div(lhs: Self, rhs: Self) -> Self {
        Self::Div(Box::new(lhs), Box::new(rhs))
    }

    pub fn rem(lhs: Self, rhs: Self) -> Self {
        Self::Mod(Box::new(lhs), Box::new(rhs))
    }

    pub fn max(lhs: Self, rhs: Self) -> Self {
        Self::Max(Box::new(lhs), Box::new(rhs))
    }

    pub fn free_vars(&self) -> BTreeSet<String> {
        let mut vars = BTreeSet::new();
        self.collect_free_vars(&mut vars);
        vars
    }

    fn collect_free_vars(&self, vars: &mut BTreeSet<String>) {
        match self {
            Self::Lit(_) => {}
            Self::Sym(name) => {
                vars.insert(name.clone());
            }
            Self::Add(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Mod(a, b)
            | Self::Max(a, b) => {
                a.collect_free_vars(vars);
                b.collect_free_vars(vars);
            }
        }
    }

    pub fn eval(&self, env: &BTreeMap<String, u64>) -> Result<u64, ShapeError> {
        match self {
            Self::Lit(n) => Ok(*n),
            Self::Sym(s) => env
                .get(s)
                .copied()
                .ok_or_else(|| ShapeError::UnboundSymbol(s.clone())),
            Self::Add(a, b) => {
                let va = a.eval(env)?;
                let vb = b.eval(env)?;
                va.checked_add(vb).ok_or(ShapeError::ArithmeticOverflow)
            }
            Self::Mul(a, b) => {
                let va = a.eval(env)?;
                let vb = b.eval(env)?;
                va.checked_mul(vb).ok_or(ShapeError::ArithmeticOverflow)
            }
            Self::Div(a, b) => {
                let va = a.eval(env)?;
                let vb = b.eval(env)?;
                if vb == 0 {
                    return Err(ShapeError::DivisionByZero);
                }
                Ok(va / vb)
            }
            Self::Mod(a, b) => {
                let va = a.eval(env)?;
                let vb = b.eval(env)?;
                if vb == 0 {
                    return Err(ShapeError::DivisionByZero);
                }
                Ok(va % vb)
            }
            Self::Max(a, b) => {
                let va = a.eval(env)?;
                let vb = b.eval(env)?;
                Ok(va.max(vb))
            }
        }
    }

    /// Returns `true` only when `self` is provably `>= 1` across all valid dimension
    /// environments (where every symbolic dimension variable `Sym` satisfies `> 0`).
    /// Prevents unsoundly rewriting `Max(1, Mod(X, 2))` or `Max(1, Div(X, 2))` to `0`-capable terms.
    pub fn is_provably_ge_one(&self) -> bool {
        match self {
            Self::Lit(n) => *n >= 1,
            Self::Sym(_) => true,
            Self::Add(a, b) | Self::Max(a, b) => {
                a.is_provably_ge_one() || b.is_provably_ge_one()
            }
            Self::Mul(a, b) => a.is_provably_ge_one() && b.is_provably_ge_one(),
            Self::Div(a, b) => matches!(b.as_ref(), Self::Lit(1)) && a.is_provably_ge_one(),
            Self::Mod(_, _) => false,
        }
    }

    pub fn simplify(&self) -> Self {
        match self {
            Self::Lit(n) => Self::Lit(*n),
            Self::Sym(s) => Self::Sym(s.clone()),
            Self::Add(a, b) => {
                let sa = a.simplify();
                let sb = b.simplify();
                match (&sa, &sb) {
                    (Self::Lit(x), Self::Lit(y)) => {
                        if let Some(sum) = x.checked_add(*y) {
                            Self::Lit(sum)
                        } else {
                            Self::Add(Box::new(sa), Box::new(sb))
                        }
                    }
                    (Self::Lit(0), other) | (other, Self::Lit(0)) => other.clone(),
                    _ => Self::Add(Box::new(sa), Box::new(sb)),
                }
            }
            Self::Mul(a, b) => {
                let sa = a.simplify();
                let sb = b.simplify();
                match (&sa, &sb) {
                    (Self::Lit(x), Self::Lit(y)) => {
                        if let Some(prod) = x.checked_mul(*y) {
                            Self::Lit(prod)
                        } else {
                            Self::Mul(Box::new(sa), Box::new(sb))
                        }
                    }
                    (Self::Lit(1), other) | (other, Self::Lit(1)) => other.clone(),
                    (Self::Lit(0), _) | (_, Self::Lit(0)) => Self::Lit(0),
                    _ => Self::Mul(Box::new(sa), Box::new(sb)),
                }
            }
            Self::Div(a, b) => {
                let sa = a.simplify();
                let sb = b.simplify();
                match (&sa, &sb) {
                    (Self::Lit(x), Self::Lit(y)) if *y != 0 => Self::Lit(x / y),
                    (other, Self::Lit(1)) => other.clone(),
                    _ => Self::Div(Box::new(sa), Box::new(sb)),
                }
            }
            Self::Mod(a, b) => {
                let sa = a.simplify();
                let sb = b.simplify();
                match (&sa, &sb) {
                    (Self::Lit(x), Self::Lit(y)) if *y != 0 => Self::Lit(x % y),
                    _ => Self::Mod(Box::new(sa), Box::new(sb)),
                }
            }
            Self::Max(a, b) => {
                let sa = a.simplify();
                let sb = b.simplify();
                match (&sa, &sb) {
                    (Self::Lit(x), Self::Lit(y)) => Self::Lit((*x).max(*y)),
                    (Self::Lit(0), other) | (other, Self::Lit(0)) => other.clone(),
                    (Self::Lit(1), other) if other.is_provably_ge_one() => other.clone(),
                    (other, Self::Lit(1)) if other.is_provably_ge_one() => other.clone(),
                    (x, y) if x == y => x.clone(),
                    _ => Self::Max(Box::new(sa), Box::new(sb)),
                }
            }
        }
    }

    pub fn to_smtlib2(&self) -> String {
        match self {
            Self::Lit(n) => n.to_string(),
            Self::Sym(s) => s.clone(),
            Self::Add(a, b) => format!("(+ {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Mul(a, b) => format!("(* {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Div(a, b) => format!("(div {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Mod(a, b) => format!("(mod {} {})", a.to_smtlib2(), b.to_smtlib2()),
            Self::Max(a, b) => {
                format!(
                    "(ite (>= {l} {r}) {l} {r})",
                    l = a.to_smtlib2(),
                    r = b.to_smtlib2()
                )
            }
        }
    }
}

impl fmt::Display for DimExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lit(n) => write!(f, "{n}"),
            Self::Sym(s) => write!(f, "{s}"),
            Self::Add(a, b) => write!(f, "({a} + {b})"),
            Self::Mul(a, b) => write!(f, "({a} * {b})"),
            Self::Div(a, b) => write!(f, "({a} / {b})"),
            Self::Mod(a, b) => write!(f, "({a} % {b})"),
            Self::Max(a, b) => write!(f, "max({a}, {b})"),
        }
    }
}

/// Primitive tensor element data types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ElemKind {
    F32,
    F64,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Bool,
}

impl ElemKind {
    pub fn size_in_bytes(&self) -> usize {
        match self {
            Self::I8 | Self::U8 | Self::Bool => 1,
            Self::I16 | Self::U16 => 2,
            Self::F32 | Self::I32 | Self::U32 => 4,
            Self::F64 | Self::I64 | Self::U64 => 8,
        }
    }

    pub fn is_float(&self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }
}

/// Statically verified multidimensional tensor type with symbolic shape and strides.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct VerifiedTensorType {
    pub shape: Vec<DimExpr>,
    pub elem: ElemKind,
    pub strides: Vec<DimExpr>,
}

impl VerifiedTensorType {
    pub fn new(shape: Vec<DimExpr>, elem: ElemKind) -> Self {
        let strides = Self::compute_contiguous_strides(&shape);
        Self {
            shape,
            elem,
            strides,
        }
    }

    pub fn with_custom_strides(
        shape: Vec<DimExpr>,
        elem: ElemKind,
        strides: Vec<DimExpr>,
    ) -> Result<Self, ShapeError> {
        if strides.len() != shape.len() {
            return Err(ShapeError::RankMismatch {
                expected: shape.len(),
                got: strides.len(),
            });
        }
        Ok(Self {
            shape,
            elem,
            strides,
        })
    }

    pub fn rank(&self) -> usize {
        self.shape.len()
    }

    pub fn volume(&self) -> DimExpr {
        if self.shape.is_empty() {
            return DimExpr::Lit(1);
        }
        let mut acc = self.shape[0].clone();
        for dim in &self.shape[1..] {
            acc = DimExpr::Mul(Box::new(acc), Box::new(dim.clone())).simplify();
        }
        acc
    }

    pub fn compute_contiguous_strides(shape: &[DimExpr]) -> Vec<DimExpr> {
        let n = shape.len();
        if n == 0 {
            return Vec::new();
        }
        let mut strides = vec![DimExpr::Lit(1); n];
        for i in (0..n.saturating_sub(1)).rev() {
            strides[i] = DimExpr::Mul(
                Box::new(strides[i + 1].clone()),
                Box::new(shape[i + 1].clone()),
            )
            .simplify();
        }
        strides
    }

    pub fn eval_shape(&self, env: &BTreeMap<String, u64>) -> Result<Vec<u64>, ShapeError> {
        self.shape.iter().map(|d| d.eval(env)).collect()
    }

    pub fn eval_strides(&self, env: &BTreeMap<String, u64>) -> Result<Vec<u64>, ShapeError> {
        self.strides.iter().map(|s| s.eval(env)).collect()
    }

    pub fn eval_volume(&self, env: &BTreeMap<String, u64>) -> Result<u64, ShapeError> {
        self.volume().eval(env)
    }

    pub fn free_vars(&self) -> BTreeSet<String> {
        let mut vars = BTreeSet::new();
        for d in &self.shape {
            vars.extend(d.free_vars());
        }
        for s in &self.strides {
            vars.extend(s.free_vars());
        }
        vars
    }
}

/// Static shape constraints enforced during verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DimConstraint {
    GtZero(String),
    Eq(DimExpr, DimExpr),
    Ge(DimExpr, DimExpr),
}

/// Primitive tensor operations subjected to shape verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TensorOp {
    MatMul {
        lhs: VerifiedTensorType,
        rhs: VerifiedTensorType,
    },
    Transpose {
        input: VerifiedTensorType,
        permutation: Vec<usize>,
    },
    Reshape {
        input: VerifiedTensorType,
        target_shape: Vec<DimExpr>,
    },
    Broadcast {
        lhs: VerifiedTensorType,
        rhs: VerifiedTensorType,
    },
    Scale {
        input: VerifiedTensorType,
    },
    Add {
        lhs: VerifiedTensorType,
        rhs: VerifiedTensorType,
    },
    Softmax {
        input: VerifiedTensorType,
        axis: usize,
    },
    ScaledDotProductAttention {
        q: VerifiedTensorType,
        k: VerifiedTensorType,
        v: VerifiedTensorType,
    },
    RmsNorm {
        input: VerifiedTensorType,
        weight: VerifiedTensorType,
        eps_bits: u64,
    },
    SwiGlu {
        gate: VerifiedTensorType,
        up: VerifiedTensorType,
    },
    Linear {
        input: VerifiedTensorType,
        weight: VerifiedTensorType,
        bias: Option<VerifiedTensorType>,
    },
}

/// Symbolic tensor computation kernel verified as a unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TensorKernel {
    pub name: String,
    pub constraints: Vec<DimConstraint>,
    pub operations: Vec<TensorOp>,
}

/// Verification report returned when all shape obligations are discharged.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedShapeReport {
    pub kernel_name: String,
    pub discharged_obligations: Vec<ShapeObligationSummary>,
    pub elapsed_micros: u64,
    pub output_types: Vec<VerifiedTensorType>,
}

/// Summary of an individual discharged shape obligation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShapeObligationSummary {
    pub op_index: usize,
    pub op_kind: String,
    pub description: String,
    pub smt_logic: String,
    pub smt_digest: [u8; 32],
}

/// Structured counterexample synthesized by Z3 when a shape obligation fails.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShapeMismatch {
    pub op_index: usize,
    pub op_name: String,
    pub obligation_desc: String,
    pub counterexample: BTreeMap<String, u64>,
    pub raw_model: String,
}

/// Errors occurring during shape analysis, evaluation, or SMT verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ShapeError {
    RankMismatch {
        expected: usize,
        got: usize,
    },
    InvalidPermutation {
        rank: usize,
        perm: Vec<usize>,
        reason: String,
    },
    InvalidAxis {
        axis: usize,
        rank: usize,
    },
    ElemKindMismatch {
        lhs: ElemKind,
        rhs: ElemKind,
    },
    UnsupportedElemKind {
        op: String,
        got: ElemKind,
    },
    InvalidEpsilon {
        eps_bits: u64,
        reason: String,
    },
    UnboundSymbol(String),
    DivisionByZero,
    ArithmeticOverflow,
    ShapeMismatch(ShapeMismatch),
    Smt(SmtError),
}

impl fmt::Display for ShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RankMismatch { expected, got } => {
                write!(f, "Tensor rank mismatch: expected {expected}, got {got}")
            }
            Self::InvalidPermutation { rank, perm, reason } => {
                write!(f, "Invalid permutation {perm:?} for rank {rank}: {reason}")
            }
            Self::InvalidAxis { axis, rank } => {
                write!(f, "Invalid axis {axis} for tensor with rank {rank}")
            }
            Self::ElemKindMismatch { lhs, rhs } => {
                write!(f, "Element kind mismatch: {lhs:?} vs {rhs:?}")
            }
            Self::UnsupportedElemKind { op, got } => {
                write!(f, "Unsupported element kind {got:?} for {op}")
            }
            Self::InvalidEpsilon { eps_bits, reason } => {
                let val = f64::from_bits(*eps_bits);
                write!(
                    f,
                    "Invalid epsilon {val:?} (bits=0x{eps_bits:016x}): {reason}"
                )
            }
            Self::UnboundSymbol(s) => write!(f, "Unbound dimension symbol '{s}'"),
            Self::DivisionByZero => write!(f, "Division by zero in dimension expression"),
            Self::ArithmeticOverflow => write!(f, "Arithmetic overflow in dimension evaluation"),
            Self::ShapeMismatch(sm) => write!(
                f,
                "Shape mismatch in op #{}: {} - {}. Counterexample: {:?}",
                sm.op_index, sm.op_name, sm.obligation_desc, sm.counterexample
            ),
            Self::Smt(e) => write!(f, "SMT driver error: {e}"),
        }
    }
}

impl std::error::Error for ShapeError {}

/// SMT Shape Verifier managing persistent Z3 queries.
pub struct ShapeVerifier {
    driver: Z3ProcessDriver,
}

/// Single shape obligation: (description, SMT logic, SMT formula).
pub type ShapeObligationItem = (String, String, String);
/// Output tensor type and list of shape obligations derived from an operation.
pub type ShapeDerivation = (VerifiedTensorType, Vec<ShapeObligationItem>);

impl ShapeVerifier {
    pub fn new() -> Result<Self, ShapeError> {
        let config = Z3Config {
            custom_binary_path: None,
            timeout_ms: 5000,
            produce_models: true,
        };
        let driver = Z3ProcessDriver::new(config).map_err(ShapeError::Smt)?;
        Ok(Self { driver })
    }

    pub fn with_driver(driver: Z3ProcessDriver) -> Self {
        Self { driver }
    }

    pub fn driver_mut(&mut self) -> &mut Z3ProcessDriver {
        &mut self.driver
    }

    pub fn verify_kernel(&mut self, kernel: &TensorKernel) -> Result<VerifiedShapeReport, ShapeError> {
        Self::verify_kernel_with_driver(&mut self.driver, kernel)
    }

    pub fn verify_kernel_with_driver(
        driver: &mut Z3ProcessDriver,
        kernel: &TensorKernel,
    ) -> Result<VerifiedShapeReport, ShapeError> {
        let t0 = std::time::Instant::now();
        let mut summaries = Vec::new();
        let mut output_types = Vec::new();

        // SWM-057: Reject contradictory (unsatisfiable) kernel constraints up-front
        // so vacuous explosion `(assert false) |- anything` can never certify invalid shapes.
        if !kernel.constraints.is_empty() {
            let sat_script = Self::build_constraints_sat_script(kernel);
            match driver
                .check_sat_raw_script(&sat_script)
                .map_err(ShapeError::Smt)?
            {
                SmtVerdict::Sat(_) => {}
                SmtVerdict::Unsat => {
                    return Err(ShapeError::ShapeMismatch(ShapeMismatch {
                        op_index: 0,
                        op_name: "KernelConstraints".to_string(),
                        obligation_desc:
                            "Contradictory (unsatisfiable) kernel dimension constraints".to_string(),
                        counterexample: BTreeMap::new(),
                        raw_model: String::new(),
                    }));
                }
                SmtVerdict::Unknown { reason } => {
                    return Err(ShapeError::Smt(SmtError::UnknownVerdict { reason }));
                }
            }
        }

        for (idx, op) in kernel.operations.iter().enumerate() {
            let (out_ty, obligations) = Self::derive_obligations(idx, op)?;
            for (desc, logic, formula) in obligations {
                let script = Self::build_refutation_script(kernel, &formula, &logic);
                let digest = *blake3::hash(script.as_bytes()).as_bytes();

                match driver.check_sat_raw_script(&script).map_err(ShapeError::Smt)? {
                    SmtVerdict::Unsat => {
                        summaries.push(ShapeObligationSummary {
                            op_index: idx,
                            op_kind: Self::op_kind_name(op).to_string(),
                            description: desc,
                            smt_logic: logic,
                            smt_digest: digest,
                        });
                    }
                    SmtVerdict::Sat(model) => {
                        let mut ce = BTreeMap::new();
                        for (k, v) in &model.assignments {
                            if let SmtValue::Int(n) = v {
                                ce.insert(k.clone(), *n as u64);
                            }
                        }
                        return Err(ShapeError::ShapeMismatch(ShapeMismatch {
                            op_index: idx,
                            op_name: Self::op_kind_name(op).to_string(),
                            obligation_desc: desc,
                            counterexample: ce,
                            raw_model: model.raw_sexpr,
                        }));
                    }
                    SmtVerdict::Unknown { reason } => {
                        return Err(ShapeError::Smt(SmtError::UnknownVerdict { reason }));
                    }
                }
            }
            output_types.push(out_ty);
        }

        let elapsed_micros = t0.elapsed().as_micros() as u64;
        Ok(VerifiedShapeReport {
            kernel_name: kernel.name.clone(),
            discharged_obligations: summaries,
            elapsed_micros,
            output_types,
        })
    }

    fn op_kind_name(op: &TensorOp) -> &'static str {
        match op {
            TensorOp::MatMul { .. } => "MatMul",
            TensorOp::Transpose { .. } => "Transpose",
            TensorOp::Reshape { .. } => "Reshape",
            TensorOp::Broadcast { .. } => "Broadcast",
            TensorOp::Scale { .. } => "Scale",
            TensorOp::Add { .. } => "Add",
            TensorOp::Softmax { .. } => "Softmax",
            TensorOp::ScaledDotProductAttention { .. } => "ScaledDotProductAttention",
            TensorOp::RmsNorm { .. } => "RmsNorm",
            TensorOp::SwiGlu { .. } => "SwiGlu",
            TensorOp::Linear { .. } => "Linear",
        }
    }

    fn derive_obligations(
        _idx: usize,
        op: &TensorOp,
    ) -> Result<ShapeDerivation, ShapeError> {
        let mut obligations = Vec::new();

        match op {
            TensorOp::MatMul { lhs, rhs } => {
                if lhs.elem != rhs.elem {
                    return Err(ShapeError::ElemKindMismatch {
                        lhs: lhs.elem,
                        rhs: rhs.elem,
                    });
                }
                match (lhs.rank(), rhs.rank()) {
                    (2, 2) => {
                        let desc = format!("MatMul 2D: inner dim {} == {}", lhs.shape[1], rhs.shape[0]);
                        let formula = format!("(= {} {})", lhs.shape[1].to_smtlib2(), rhs.shape[0].to_smtlib2());
                        obligations.push((desc, "QF_LIA".into(), formula));
                        let out_shape = vec![lhs.shape[0].clone(), rhs.shape[1].clone()];
                        Ok((VerifiedTensorType::new(out_shape, lhs.elem), obligations))
                    }
                    (3, 3) => {
                        let desc_batch = format!("MatMul 3D: batch dim {} == {}", lhs.shape[0], rhs.shape[0]);
                        let formula_batch = format!("(= {} {})", lhs.shape[0].to_smtlib2(), rhs.shape[0].to_smtlib2());
                        obligations.push((desc_batch, "QF_LIA".into(), formula_batch));

                        let desc_inner = format!("MatMul 3D: inner dim {} == {}", lhs.shape[2], rhs.shape[1]);
                        let formula_inner = format!("(= {} {})", lhs.shape[2].to_smtlib2(), rhs.shape[1].to_smtlib2());
                        obligations.push((desc_inner, "QF_LIA".into(), formula_inner));

                        let out_shape = vec![lhs.shape[0].clone(), lhs.shape[1].clone(), rhs.shape[2].clone()];
                        Ok((VerifiedTensorType::new(out_shape, lhs.elem), obligations))
                    }
                    _ => Err(ShapeError::RankMismatch {
                        expected: 2,
                        got: lhs.rank(),
                    }),
                }
            }
            TensorOp::Transpose { input, permutation } => {
                let rank = input.rank();
                if permutation.len() != rank {
                    return Err(ShapeError::InvalidPermutation {
                        rank,
                        perm: permutation.clone(),
                        reason: "Permutation length must equal tensor rank".into(),
                    });
                }
                let mut seen = vec![false; rank];
                for &p in permutation {
                    if p >= rank || seen[p] {
                        return Err(ShapeError::InvalidPermutation {
                            rank,
                            perm: permutation.clone(),
                            reason: "Permutation must contain distinct indices in 0..rank-1".into(),
                        });
                    }
                    seen[p] = true;
                }
                let out_shape = permutation.iter().map(|&p| input.shape[p].clone()).collect();
                Ok((VerifiedTensorType::new(out_shape, input.elem), obligations))
            }
            TensorOp::Reshape { input, target_shape } => {
                let in_vol = input.volume();
                let mut out_vol = DimExpr::Lit(1);
                for d in target_shape {
                    out_vol = DimExpr::Mul(Box::new(out_vol), Box::new(d.clone())).simplify();
                }
                let desc = format!("Reshape: volume conservation {in_vol} == {out_vol}");
                let formula = format!("(= {} {})", in_vol.to_smtlib2(), out_vol.to_smtlib2());
                obligations.push((desc, "QF_NIA".into(), formula));
                Ok((VerifiedTensorType::new(target_shape.clone(), input.elem), obligations))
            }
            TensorOp::Broadcast { lhs, rhs } => {
                if lhs.elem != rhs.elem {
                    return Err(ShapeError::ElemKindMismatch {
                        lhs: lhs.elem,
                        rhs: rhs.elem,
                    });
                }
                let max_rank = lhs.rank().max(rhs.rank());
                let mut out_shape = Vec::with_capacity(max_rank);

                for i in 0..max_rank {
                    let d_lhs = if i < max_rank - lhs.rank() {
                        DimExpr::Lit(1)
                    } else {
                        lhs.shape[i - (max_rank - lhs.rank())].clone()
                    };
                    let d_rhs = if i < max_rank - rhs.rank() {
                        DimExpr::Lit(1)
                    } else {
                        rhs.shape[i - (max_rank - rhs.rank())].clone()
                    };

                    let desc = format!("Broadcast dim #{i}: ({d_lhs} == {d_rhs} || {d_lhs} == 1 || {d_rhs} == 1)");
                    let formula = format!(
                        "(or (= {s_l} {s_r}) (= {s_l} 1) (= {s_r} 1))",
                        s_l = d_lhs.to_smtlib2(),
                        s_r = d_rhs.to_smtlib2()
                    );
                    obligations.push((desc, "QF_LIA".into(), formula));

                    // Resulting dimension is max(d_lhs, d_rhs)
                    let out_dim = if d_lhs == DimExpr::Lit(1) {
                        d_rhs
                    } else if d_rhs == DimExpr::Lit(1) || d_lhs == d_rhs {
                        d_lhs
                    } else {
                        DimExpr::max(d_lhs, d_rhs).simplify()
                    };
                    out_shape.push(out_dim);
                }
                Ok((VerifiedTensorType::new(out_shape, lhs.elem), obligations))
            }
            TensorOp::Scale { input } => Ok((input.clone(), obligations)),
            TensorOp::Add { lhs, rhs } => {
                if lhs.elem != rhs.elem {
                    return Err(ShapeError::ElemKindMismatch {
                        lhs: lhs.elem,
                        rhs: rhs.elem,
                    });
                }
                if lhs.rank() != rhs.rank() {
                    return Err(ShapeError::RankMismatch {
                        expected: lhs.rank(),
                        got: rhs.rank(),
                    });
                }
                for i in 0..lhs.rank() {
                    let desc = format!("Add dim #{i}: {} == {}", lhs.shape[i], rhs.shape[i]);
                    let formula = format!("(= {} {})", lhs.shape[i].to_smtlib2(), rhs.shape[i].to_smtlib2());
                    obligations.push((desc, "QF_LIA".into(), formula));
                }
                Ok((lhs.clone(), obligations))
            }
            TensorOp::Softmax { input, axis } => {
                if *axis >= input.rank() {
                    return Err(ShapeError::InvalidAxis {
                        axis: *axis,
                        rank: input.rank(),
                    });
                }
                Ok((input.clone(), obligations))
            }
            TensorOp::ScaledDotProductAttention { q, k, v } => {
                if q.elem != k.elem || k.elem != v.elem {
                    return Err(ShapeError::ElemKindMismatch {
                        lhs: q.elem,
                        rhs: k.elem,
                    });
                }
                if q.rank() != 3 || k.rank() != 3 || v.rank() != 3 {
                    return Err(ShapeError::RankMismatch {
                        expected: 3,
                        got: q.rank(),
                    });
                }
                // Batch equality
                let desc_b = format!("Attention batch match: {} == {} && {} == {}", q.shape[0], k.shape[0], k.shape[0], v.shape[0]);
                let formula_b = format!(
                    "(and (= {} {}) (= {} {}))",
                    q.shape[0].to_smtlib2(),
                    k.shape[0].to_smtlib2(),
                    k.shape[0].to_smtlib2(),
                    v.shape[0].to_smtlib2()
                );
                obligations.push((desc_b, "QF_LIA".into(), formula_b));

                // Head/Feature dim match between Q and K
                let desc_dk = format!("Attention feature dim match: {} == {}", q.shape[2], k.shape[2]);
                let formula_dk = format!("(= {} {})", q.shape[2].to_smtlib2(), k.shape[2].to_smtlib2());
                obligations.push((desc_dk, "QF_LIA".into(), formula_dk));

                // Sequence length match between K and V
                let desc_skv = format!("Attention KV sequence length match: {} == {}", k.shape[1], v.shape[1]);
                let formula_skv = format!("(= {} {})", k.shape[1].to_smtlib2(), v.shape[1].to_smtlib2());
                obligations.push((desc_skv, "QF_LIA".into(), formula_skv));

                let out_shape = vec![q.shape[0].clone(), q.shape[1].clone(), v.shape[2].clone()];
                Ok((VerifiedTensorType::new(out_shape, q.elem), obligations))
            }
            TensorOp::RmsNorm {
                input,
                weight,
                eps_bits,
            } => {
                if input.rank() == 0 {
                    return Err(ShapeError::RankMismatch {
                        expected: 1,
                        got: 0,
                    });
                }
                if weight.rank() != 1 {
                    return Err(ShapeError::RankMismatch {
                        expected: 1,
                        got: weight.rank(),
                    });
                }
                if input.elem != weight.elem {
                    return Err(ShapeError::ElemKindMismatch {
                        lhs: input.elem,
                        rhs: weight.elem,
                    });
                }
                if !input.elem.is_float() {
                    return Err(ShapeError::UnsupportedElemKind {
                        op: "RmsNorm".into(),
                        got: input.elem,
                    });
                }
                let eps = f64::from_bits(*eps_bits);
                if !eps.is_finite() || eps <= 0.0 {
                    return Err(ShapeError::InvalidEpsilon {
                        eps_bits: *eps_bits,
                        reason: "RmsNorm epsilon must be finite and strictly positive (eps > 0.0)"
                            .into(),
                    });
                }
                let last_dim = &input.shape[input.rank() - 1];
                let desc = format!(
                    "RmsNorm: input last dim {} == weight dim {}",
                    last_dim, weight.shape[0]
                );
                let formula = format!("(= {} {})", last_dim.to_smtlib2(), weight.shape[0].to_smtlib2());
                obligations.push((desc, "QF_LIA".into(), formula));
                Ok((input.clone(), obligations))
            }
            TensorOp::SwiGlu { gate, up } => {
                if gate.elem != up.elem {
                    return Err(ShapeError::ElemKindMismatch {
                        lhs: gate.elem,
                        rhs: up.elem,
                    });
                }
                if !gate.elem.is_float() {
                    return Err(ShapeError::UnsupportedElemKind {
                        op: "SwiGlu".into(),
                        got: gate.elem,
                    });
                }
                if gate.rank() != up.rank() {
                    return Err(ShapeError::RankMismatch {
                        expected: gate.rank(),
                        got: up.rank(),
                    });
                }
                for i in 0..gate.rank() {
                    let desc = format!(
                        "SwiGlu dim #{i}: {} == {}",
                        gate.shape[i], up.shape[i]
                    );
                    let formula = format!(
                        "(= {} {})",
                        gate.shape[i].to_smtlib2(),
                        up.shape[i].to_smtlib2()
                    );
                    obligations.push((desc, "QF_LIA".into(), formula));
                }
                Ok((gate.clone(), obligations))
            }
            TensorOp::Linear {
                input,
                weight,
                bias,
            } => {
                if input.rank() == 0 {
                    return Err(ShapeError::RankMismatch {
                        expected: 1,
                        got: 0,
                    });
                }
                if weight.rank() != 2 {
                    return Err(ShapeError::RankMismatch {
                        expected: 2,
                        got: weight.rank(),
                    });
                }
                if input.elem != weight.elem {
                    return Err(ShapeError::ElemKindMismatch {
                        lhs: input.elem,
                        rhs: weight.elem,
                    });
                }
                if !input.elem.is_float() {
                    return Err(ShapeError::UnsupportedElemKind {
                        op: "Linear".into(),
                        got: input.elem,
                    });
                }
                let in_last = &input.shape[input.rank() - 1];
                let desc_in = format!(
                    "Linear: input in_features {} == weight in_features {}",
                    in_last, weight.shape[1]
                );
                let formula_in = format!(
                    "(= {} {})",
                    in_last.to_smtlib2(),
                    weight.shape[1].to_smtlib2()
                );
                obligations.push((desc_in, "QF_LIA".into(), formula_in));

                if let Some(b) = bias {
                    if b.elem != input.elem {
                        return Err(ShapeError::ElemKindMismatch {
                            lhs: input.elem,
                            rhs: b.elem,
                        });
                    }
                    if b.rank() != 1 {
                        return Err(ShapeError::RankMismatch {
                            expected: 1,
                            got: b.rank(),
                        });
                    }
                    let desc_bias = format!(
                        "Linear: bias dim {} == weight out_features {}",
                        b.shape[0], weight.shape[0]
                    );
                    let formula_bias = format!(
                        "(= {} {})",
                        b.shape[0].to_smtlib2(),
                        weight.shape[0].to_smtlib2()
                    );
                    obligations.push((desc_bias, "QF_LIA".into(), formula_bias));
                }

                let mut out_shape = input.shape[..input.rank() - 1].to_vec();
                out_shape.push(weight.shape[0].clone());
                Ok((VerifiedTensorType::new(out_shape, input.elem), obligations))
            }
        }
    }

    fn collect_kernel_vars(kernel: &TensorKernel) -> BTreeSet<String> {
        let mut vars = BTreeSet::new();
        for op in &kernel.operations {
            match op {
                TensorOp::MatMul { lhs, rhs }
                | TensorOp::Add { lhs, rhs }
                | TensorOp::Broadcast { lhs, rhs } => {
                    vars.extend(lhs.free_vars());
                    vars.extend(rhs.free_vars());
                }
                TensorOp::Transpose { input, .. }
                | TensorOp::Scale { input }
                | TensorOp::Softmax { input, .. } => {
                    vars.extend(input.free_vars());
                }
                TensorOp::Reshape {
                    input,
                    target_shape,
                } => {
                    vars.extend(input.free_vars());
                    for d in target_shape {
                        vars.extend(d.free_vars());
                    }
                }
                TensorOp::ScaledDotProductAttention { q, k, v } => {
                    vars.extend(q.free_vars());
                    vars.extend(k.free_vars());
                    vars.extend(v.free_vars());
                }
                TensorOp::RmsNorm { input, weight, .. } => {
                    vars.extend(input.free_vars());
                    vars.extend(weight.free_vars());
                }
                TensorOp::SwiGlu { gate, up } => {
                    vars.extend(gate.free_vars());
                    vars.extend(up.free_vars());
                }
                TensorOp::Linear {
                    input,
                    weight,
                    bias,
                } => {
                    vars.extend(input.free_vars());
                    vars.extend(weight.free_vars());
                    if let Some(b) = bias {
                        vars.extend(b.free_vars());
                    }
                }
            }
        }
        for c in &kernel.constraints {
            match c {
                DimConstraint::GtZero(sym) => {
                    vars.insert(sym.clone());
                }
                DimConstraint::Eq(a, b) | DimConstraint::Ge(a, b) => {
                    vars.extend(a.free_vars());
                    vars.extend(b.free_vars());
                }
            }
        }
        vars
    }

    fn append_declarations_and_constraints(
        script: &mut String,
        vars: &BTreeSet<String>,
        constraints: &[DimConstraint],
    ) {
        for v in vars {
            script.push_str(&format!("(declare-const {v} Int)\n"));
            // Enforce domain constraint: tensor dimensions must be strictly positive
            script.push_str(&format!("(assert (> {v} 0))\n"));
        }

        for c in constraints {
            match c {
                DimConstraint::GtZero(sym) => {
                    script.push_str(&format!("(assert (> {sym} 0))\n"));
                }
                DimConstraint::Eq(a, b) => {
                    script.push_str(&format!(
                        "(assert (= {} {}))\n",
                        a.to_smtlib2(),
                        b.to_smtlib2()
                    ));
                }
                DimConstraint::Ge(a, b) => {
                    script.push_str(&format!(
                        "(assert (>= {} {}))\n",
                        a.to_smtlib2(),
                        b.to_smtlib2()
                    ));
                }
            }
        }
    }

    fn build_constraints_sat_script(kernel: &TensorKernel) -> String {
        let mut script = String::with_capacity(256);
        let vars = Self::collect_kernel_vars(kernel);
        Self::append_declarations_and_constraints(&mut script, &vars, &kernel.constraints);
        script.push_str("(check-sat)\n");
        script
    }

    fn build_refutation_script(kernel: &TensorKernel, formula: &str, _logic: &str) -> String {
        let mut script = String::with_capacity(512);
        let vars = Self::collect_kernel_vars(kernel);
        Self::append_declarations_and_constraints(&mut script, &vars, &kernel.constraints);

        // Assert negation of obligation
        script.push_str(&format!("(assert (not {formula}))\n"));
        script.push_str("(check-sat)\n");

        script
    }
}

/// Helper function verifying a tensor kernel using an external Z3 driver.
pub fn verify_shapes(
    driver: &mut Z3ProcessDriver,
    kernel: &TensorKernel,
) -> Result<VerifiedShapeReport, ShapeError> {
    ShapeVerifier::verify_kernel_with_driver(driver, kernel)
}

/// Dense multi-dimensional tensor evaluator in pure Safe Rust.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DenseTensor<T = f32> {
    pub shape: Vec<usize>,
    pub strides: Vec<usize>,
    pub data: Vec<T>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EvalError {
    ShapeMismatch { expected: Vec<usize>, got: Vec<usize> },
    RankMismatch { expected: usize, got: usize },
    InvalidAxis { axis: usize, rank: usize },
    InvalidPermutation { rank: usize, perm: Vec<usize>, reason: String },
    DataLengthMismatch { expected: usize, got: usize },
    IndexOutOfBounds { indices: Vec<usize>, shape: Vec<usize> },
    UnsupportedMatMulRanks { lhs: Vec<usize>, rhs: Vec<usize> },
    BroadcastIncompatible { lhs: Vec<usize>, rhs: Vec<usize> },
    NonFiniteValue { desc: String },
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ShapeMismatch { expected, got } => {
                write!(f, "Tensor shape mismatch: expected {expected:?}, got {got:?}")
            }
            Self::RankMismatch { expected, got } => {
                write!(f, "Tensor rank mismatch: expected {expected}, got {got}")
            }
            Self::InvalidAxis { axis, rank } => {
                write!(f, "Invalid axis {axis} for rank {rank}")
            }
            Self::InvalidPermutation { rank, perm, reason } => {
                write!(f, "Invalid permutation {perm:?} for rank {rank}: {reason}")
            }
            Self::DataLengthMismatch { expected, got } => {
                write!(f, "Data length mismatch: expected {expected}, got {got}")
            }
            Self::IndexOutOfBounds { indices, shape } => {
                write!(f, "Index {indices:?} out of bounds for shape {shape:?}")
            }
            Self::UnsupportedMatMulRanks { lhs, rhs } => {
                write!(f, "Unsupported MatMul ranks: lhs {lhs:?}, rhs {rhs:?}")
            }
            Self::BroadcastIncompatible { lhs, rhs } => {
                write!(f, "Shapes {lhs:?} and {rhs:?} are broadcast-incompatible")
            }
            Self::NonFiniteValue { desc } => {
                write!(f, "Non-finite floating-point value encountered: {desc}")
            }
        }
    }
}

impl std::error::Error for EvalError {}

impl<T: Copy + Default + 'static> DenseTensor<T> {
    pub fn from_vec(shape: Vec<usize>, data: Vec<T>) -> Result<Self, EvalError> {
        let expected_len: usize = if shape.is_empty() { 0 } else { shape.iter().product() };
        if data.len() != expected_len {
            return Err(EvalError::DataLengthMismatch {
                expected: expected_len,
                got: data.len(),
            });
        }
        let strides = Self::compute_contiguous_strides(&shape);
        Ok(Self { shape, strides, data })
    }

    pub fn zeros(shape: Vec<usize>) -> Self {
        let len = if shape.is_empty() { 0 } else { shape.iter().product() };
        let data = vec![T::default(); len];
        let strides = Self::compute_contiguous_strides(&shape);
        Self { shape, strides, data }
    }

    pub fn rank(&self) -> usize {
        self.shape.len()
    }

    pub fn compute_contiguous_strides(shape: &[usize]) -> Vec<usize> {
        let n = shape.len();
        if n == 0 {
            return Vec::new();
        }
        let mut strides = vec![1; n];
        for i in (0..n.saturating_sub(1)).rev() {
            strides[i] = strides[i + 1] * shape[i + 1];
        }
        strides
    }

    pub fn offset(&self, indices: &[usize]) -> Result<usize, EvalError> {
        if indices.len() != self.shape.len() {
            return Err(EvalError::RankMismatch {
                expected: self.shape.len(),
                got: indices.len(),
            });
        }
        if indices.len() != self.strides.len() {
            return Err(EvalError::RankMismatch {
                expected: self.shape.len(),
                got: self.strides.len(),
            });
        }
        let mut off: usize = 0;
        for (i, (&idx, &dim)) in indices.iter().zip(&self.shape).enumerate() {
            if idx >= dim {
                return Err(EvalError::IndexOutOfBounds {
                    indices: indices.to_vec(),
                    shape: self.shape.clone(),
                });
            }
            let step = idx.checked_mul(self.strides[i]).ok_or_else(|| {
                EvalError::IndexOutOfBounds {
                    indices: indices.to_vec(),
                    shape: self.shape.clone(),
                }
            })?;
            off = off
                .checked_add(step)
                .ok_or_else(|| EvalError::IndexOutOfBounds {
                    indices: indices.to_vec(),
                    shape: self.shape.clone(),
                })?;
        }
        if off >= self.data.len() {
            return Err(EvalError::IndexOutOfBounds {
                indices: indices.to_vec(),
                shape: self.shape.clone(),
            });
        }
        Ok(off)
    }

    pub fn get(&self, indices: &[usize]) -> Result<T, EvalError> {
        let off = self.offset(indices)?;
        Ok(self.data[off])
    }

    pub fn set(&mut self, indices: &[usize], val: T) -> Result<(), EvalError> {
        let off = self.offset(indices)?;
        self.data[off] = val;
        Ok(())
    }

    pub fn to_contiguous_vec(&self) -> Result<Vec<T>, EvalError> {
        let total_len: usize = if self.shape.is_empty() {
            0
        } else {
            self.shape.iter().product()
        };
        if total_len == 0 {
            return Ok(Vec::new());
        }
        let contig = Self::compute_contiguous_strides(&self.shape);
        if self.strides == contig && self.data.len() == total_len {
            return Ok(self.data.clone());
        }
        let rank = self.rank();
        let mut out = vec![T::default(); total_len];
        for (idx, slot) in out.iter_mut().enumerate() {
            let mut rem = idx;
            let mut coords = vec![0usize; rank];
            for (dim_pos, &stride) in contig.iter().enumerate() {
                if let Some(q) = rem.checked_div(stride) {
                    coords[dim_pos] = q;
                    rem %= stride;
                } else {
                    coords[dim_pos] = 0;
                }
            }
            *slot = self.get(&coords)?;
        }
        Ok(out)
    }
}

/// Branch-guarded overflow-safe logistic sigmoid in IEEE-754 `f64`:
/// `g >= 0 => 1 / (1 + exp(-g))`, `g < 0 => exp(g) / (1 + exp(g))`.
#[inline]
pub(crate) fn stable_sigmoid_f64(g: f64) -> f64 {
    if g >= 0.0 {
        1.0 / (1.0 + (-g).exp())
    } else {
        let eg = g.exp();
        eg / (1.0 + eg)
    }
}

impl DenseTensor<f32> {
    /// Pure Safe-Rust 2D and 3D Batched Matrix Multiplication.
    /// Uses cache-friendly (i, k, j) loop ordering.
    pub fn matmul(&self, other: &Self) -> Result<Self, EvalError> {
        match (self.rank(), other.rank()) {
            (2, 2) => {
                let m = self.shape[0];
                let k = self.shape[1];
                let k2 = other.shape[0];
                let n = other.shape[1];

                if k != k2 {
                    return Err(EvalError::ShapeMismatch {
                        expected: vec![m, k],
                        got: vec![k2, n],
                    });
                }

                let mut out_data = vec![0.0f32; m * n];
                for i in 0..m {
                    for kk in 0..k {
                        let a_val = self.data[i * self.strides[0] + kk * self.strides[1]];
                        for j in 0..n {
                            out_data[i * n + j] += a_val * other.data[kk * other.strides[0] + j * other.strides[1]];
                        }
                    }
                }
                Self::from_vec(vec![m, n], out_data)
            }
            (3, 3) => {
                let b = self.shape[0];
                let m = self.shape[1];
                let k = self.shape[2];
                let b2 = other.shape[0];
                let k2 = other.shape[1];
                let n = other.shape[2];

                if b != b2 || k != k2 {
                    return Err(EvalError::ShapeMismatch {
                        expected: vec![b, m, k],
                        got: vec![b2, k2, n],
                    });
                }

                let mut out_data = vec![0.0f32; b * m * n];
                for batch in 0..b {
                    let a_batch_off = batch * self.strides[0];
                    let b_batch_off = batch * other.strides[0];
                    let out_batch_off = batch * m * n;

                    for i in 0..m {
                        for kk in 0..k {
                            let a_val = self.data[a_batch_off + i * self.strides[1] + kk * self.strides[2]];
                            for j in 0..n {
                                out_data[out_batch_off + i * n + j] +=
                                    a_val * other.data[b_batch_off + kk * other.strides[1] + j * other.strides[2]];
                            }
                        }
                    }
                }
                Self::from_vec(vec![b, m, n], out_data)
            }
            _ => Err(EvalError::UnsupportedMatMulRanks {
                lhs: self.shape.clone(),
                rhs: other.shape.clone(),
            }),
        }
    }

    /// Pure Safe-Rust general N-D tensor transpose given permutation vector.
    #[allow(clippy::needless_range_loop)]
    pub fn transpose(&self, perm: &[usize]) -> Result<Self, EvalError> {
        let rank = self.rank();
        if perm.len() != rank {
            return Err(EvalError::InvalidPermutation {
                rank,
                perm: perm.to_vec(),
                reason: "Permutation length must equal tensor rank".into(),
            });
        }
        let mut seen = vec![false; rank];
        for &p in perm {
            if p >= rank || seen[p] {
                return Err(EvalError::InvalidPermutation {
                    rank,
                    perm: perm.to_vec(),
                    reason: "Permutation must contain distinct indices in 0..rank-1".into(),
                });
            }
            seen[p] = true;
        }

        let out_shape: Vec<usize> = perm.iter().map(|&p| self.shape[p]).collect();
        let total_len: usize = out_shape.iter().product();
        let mut out_data = vec![0.0f32; total_len];
        let out_strides = Self::compute_contiguous_strides(&out_shape);

        // Map every element from output coordinate back to input coordinate
        for out_idx in 0..total_len {
            let mut rem = out_idx;
            let mut in_coords = vec![0; rank];
            for (dim_pos, &out_stride) in out_strides.iter().enumerate() {
                let coord = rem / out_stride;
                rem %= out_stride;
                in_coords[perm[dim_pos]] = coord;
            }
            let in_offset = self.offset(&in_coords)?;
            out_data[out_idx] = self.data[in_offset];
        }

        Self::from_vec(out_shape, out_data)
    }

    /// Multiplies all tensor elements by a scalar factor.
    pub fn scale(&self, factor: f32) -> Self {
        let out_data: Vec<f32> = self.data.iter().map(|&x| x * factor).collect();
        Self {
            shape: self.shape.clone(),
            strides: self.strides.clone(),
            data: out_data,
        }
    }

    /// Elementwise or broadcast addition of two tensors.
    #[allow(clippy::needless_range_loop)]
    pub fn add(&self, other: &Self) -> Result<Self, EvalError> {
        if self.shape == other.shape {
            let total_len: usize = if self.shape.is_empty() {
                0
            } else {
                self.shape.iter().product()
            };
            let contig = Self::compute_contiguous_strides(&self.shape);
            if self.strides == contig
                && other.strides == contig
                && self.data.len() == total_len
                && other.data.len() == total_len
            {
                let out_data: Vec<f32> = self
                    .data
                    .iter()
                    .zip(&other.data)
                    .map(|(&a, &b)| a + b)
                    .collect();
                return Self::from_vec(self.shape.clone(), out_data);
            }

            let rank = self.rank();
            let mut out_data = vec![0.0f32; total_len];
            for out_idx in 0..total_len {
                let mut rem = out_idx;
                let mut coords = vec![0; rank];
                for (dim_pos, &out_stride) in contig.iter().enumerate() {
                    if let Some(q) = rem.checked_div(out_stride) {
                        coords[dim_pos] = q;
                        rem %= out_stride;
                    } else {
                        coords[dim_pos] = 0;
                    }
                }
                out_data[out_idx] = self.get(&coords)? + other.get(&coords)?;
            }
            return Self::from_vec(self.shape.clone(), out_data);
        }

        // Support NumPy-style broadcasting
        let rank_a = self.rank();
        let rank_b = other.rank();
        let max_rank = rank_a.max(rank_b);

        let mut out_shape = vec![0; max_rank];
        for i in 0..max_rank {
            let dim_a = if i < max_rank - rank_a {
                1
            } else {
                self.shape[i - (max_rank - rank_a)]
            };
            let dim_b = if i < max_rank - rank_b {
                1
            } else {
                other.shape[i - (max_rank - rank_b)]
            };

            if dim_a == dim_b {
                out_shape[i] = dim_a;
            } else if dim_a == 1 {
                out_shape[i] = dim_b;
            } else if dim_b == 1 {
                out_shape[i] = dim_a;
            } else {
                return Err(EvalError::BroadcastIncompatible {
                    lhs: self.shape.clone(),
                    rhs: other.shape.clone(),
                });
            }
        }

        let total_len: usize = if out_shape.is_empty() {
            0
        } else {
            out_shape.iter().product()
        };
        let mut out_data = vec![0.0f32; total_len];
        let out_strides = Self::compute_contiguous_strides(&out_shape);

        for out_idx in 0..total_len {
            let mut rem = out_idx;
            let mut coords_a = Vec::with_capacity(rank_a);
            let mut coords_b = Vec::with_capacity(rank_b);

            for (dim_pos, &out_stride) in out_strides.iter().enumerate() {
                let coord = if let Some(c) = rem.checked_div(out_stride) {
                    rem %= out_stride;
                    c
                } else {
                    0
                };

                if dim_pos >= max_rank - rank_a {
                    let a_dim_idx = dim_pos - (max_rank - rank_a);
                    coords_a.push(if self.shape[a_dim_idx] == 1 { 0 } else { coord });
                }
                if dim_pos >= max_rank - rank_b {
                    let b_dim_idx = dim_pos - (max_rank - rank_b);
                    coords_b.push(if other.shape[b_dim_idx] == 1 { 0 } else { coord });
                }
            }

            let val_a = self.get(&coords_a)?;
            let val_b = other.get(&coords_b)?;
            out_data[out_idx] = val_a + val_b;
        }

        Self::from_vec(out_shape, out_data)
    }

    /// Numerically stable Softmax along a specified axis:
    /// z_i -> exp(z_i - max(z)) / sum(exp(z_j - max(z)))
    /// Prevents IEEE-754 overflow on extreme logits (e.g. 1000.0).
    pub fn softmax(&self, axis: usize) -> Result<Self, EvalError> {
        let rank = self.rank();
        if axis >= rank {
            return Err(EvalError::InvalidAxis { axis, rank });
        }
        if self.strides.len() != rank {
            return Err(EvalError::RankMismatch {
                expected: rank,
                got: self.strides.len(),
            });
        }

        let total_len: usize = self.shape.iter().product();
        if total_len == 0 {
            return Self::from_vec(self.shape.clone(), Vec::new());
        }

        let axis_len = self.shape[axis];
        let outer_shape = &self.shape[0..axis];
        let inner_shape = &self.shape[axis + 1..rank];
        let outer_len: usize = outer_shape.iter().product();
        let inner_len: usize = inner_shape.iter().product();
        let outer_contig = Self::compute_contiguous_strides(outer_shape);
        let inner_contig = Self::compute_contiguous_strides(inner_shape);
        let axis_in_stride = self.strides[axis];

        let mut out_data = vec![0.0f32; total_len];

        for o in 0..outer_len {
            let mut rem_o = o;
            let mut in_outer_off: usize = 0;
            for (d, &os) in outer_contig.iter().enumerate() {
                let c = rem_o / os;
                rem_o %= os;
                in_outer_off = in_outer_off
                    .checked_add(c.checked_mul(self.strides[d]).ok_or_else(|| {
                        EvalError::IndexOutOfBounds {
                            indices: vec![c],
                            shape: self.shape.clone(),
                        }
                    })?)
                    .ok_or_else(|| EvalError::IndexOutOfBounds {
                        indices: vec![c],
                        shape: self.shape.clone(),
                    })?;
            }

            for i in 0..inner_len {
                let mut rem_i = i;
                let mut in_inner_off: usize = 0;
                for (d, &is) in inner_contig.iter().enumerate() {
                    let c = rem_i / is;
                    rem_i %= is;
                    let stride = self.strides[axis + 1 + d];
                    in_inner_off = in_inner_off
                        .checked_add(c.checked_mul(stride).ok_or_else(|| {
                            EvalError::IndexOutOfBounds {
                                indices: vec![c],
                                shape: self.shape.clone(),
                            }
                        })?)
                        .ok_or_else(|| EvalError::IndexOutOfBounds {
                            indices: vec![c],
                            shape: self.shape.clone(),
                        })?;
                }

                let base_in = in_outer_off.checked_add(in_inner_off).ok_or_else(|| {
                    EvalError::IndexOutOfBounds {
                        indices: Vec::new(),
                        shape: self.shape.clone(),
                    }
                })?;

                // Find maximum along axis via strided offsets
                let mut max_val = f32::NEG_INFINITY;
                for a in 0..axis_len {
                    let in_idx = a
                        .checked_mul(axis_in_stride)
                        .and_then(|s| base_in.checked_add(s))
                        .ok_or_else(|| EvalError::IndexOutOfBounds {
                            indices: vec![a],
                            shape: self.shape.clone(),
                        })?;
                    if in_idx >= self.data.len() {
                        return Err(EvalError::IndexOutOfBounds {
                            indices: vec![a],
                            shape: self.shape.clone(),
                        });
                    }
                    let val = self.data[in_idx];
                    if val > max_val {
                        max_val = val;
                    }
                }

                // Compute sum of exp(val - max_val)
                let mut sum_exp = 0.0f32;
                for a in 0..axis_len {
                    let in_idx = base_in + a * axis_in_stride;
                    let out_idx = o * (axis_len * inner_len) + a * inner_len + i;
                    let exp_val = (self.data[in_idx] - max_val).exp();
                    out_data[out_idx] = exp_val;
                    sum_exp += exp_val;
                }

                // Normalize
                let inv_sum = 1.0f32 / sum_exp;
                for a in 0..axis_len {
                    let out_idx = o * (axis_len * inner_len) + a * inner_len + i;
                    out_data[out_idx] *= inv_sum;
                }
            }
        }

        Self::from_vec(self.shape.clone(), out_data)
    }

    /// Multi-head Scaled Dot-Product Attention:
    /// Attention(Q, K, V) = Softmax(Q K^T / sqrt(d_k)) V
    /// Matches Rosetta Example 2 (NeuralCore scaled_dot_product_attention).
    pub fn scaled_dot_product_attention(
        q: &Self,
        k: &Self,
        v: &Self,
        scale: f32,
    ) -> Result<Self, EvalError> {
        if q.rank() != 3 || k.rank() != 3 || v.rank() != 3 {
            return Err(EvalError::RankMismatch {
                expected: 3,
                got: q.rank(),
            });
        }
        // 1. Transpose K: [B, S, D] -> [B, D, S]
        let k_t = k.transpose(&[0, 2, 1])?;

        // 2. Batched MatMul: [B, S, D] x [B, D, S] -> [B, S, S]
        let scores = q.matmul(&k_t)?;

        // 3. Scale scores
        let scaled_scores = scores.scale(scale);

        // 4. Numerically stable softmax along last dimension (axis 2)
        let weights = scaled_scores.softmax(2)?;

        // 5. Output Projection: [B, S, S] x [B, S, D] -> [B, S, D]
        let out = weights.matmul(v)?;

        Ok(out)
    }

    /// Root-Mean-Square Layer Normalization over the last dimension (`[..., D]` with weight `[D]`).
    /// Accumulates mean-square in `f64` for overflow safety.
    pub fn rms_norm(&self, weight: &Self, eps: f64) -> Result<Self, EvalError> {
        if self.rank() == 0 {
            return Err(EvalError::RankMismatch {
                expected: 1,
                got: 0,
            });
        }
        if weight.rank() != 1 {
            return Err(EvalError::RankMismatch {
                expected: 1,
                got: weight.rank(),
            });
        }
        let d = self.shape[self.rank() - 1];
        if weight.shape[0] != d {
            return Err(EvalError::ShapeMismatch {
                expected: vec![d],
                got: weight.shape.clone(),
            });
        }
        if !eps.is_finite() || eps <= 0.0 {
            return Err(EvalError::NonFiniteValue {
                desc: format!("RmsNorm epsilon must be finite and > 0.0, got {eps:?}"),
            });
        }

        let x_flat = self.to_contiguous_vec()?;
        let w_flat = weight.to_contiguous_vec()?;
        if x_flat.is_empty() || d == 0 {
            return Self::from_vec(self.shape.clone(), Vec::new());
        }

        let num_rows = x_flat.len() / d;
        let d_f64 = d as f64;
        let mut out_data = vec![0.0f32; x_flat.len()];

        for r in 0..num_rows {
            let base = r * d;
            let row = &x_flat[base..base + d];
            let mut sum_sq = 0.0f64;
            for &val in row {
                let vf = val as f64;
                sum_sq += vf * vf;
            }
            let rrms = (sum_sq / d_f64 + eps).sqrt().recip();
            for (i, &val) in row.iter().enumerate() {
                out_data[base + i] = ((val as f64) * rrms * (w_flat[i] as f64)) as f32;
            }
        }

        Self::from_vec(self.shape.clone(), out_data)
    }

    /// SwiGLU gated activation: `SwiGLU(gate, up) = (gate * sigmoid(gate)) * up`
    /// using branch-guarded overflow-safe `f64` sigmoid.
    pub fn swiglu(gate: &Self, up: &Self) -> Result<Self, EvalError> {
        if gate.shape != up.shape {
            return Err(EvalError::ShapeMismatch {
                expected: gate.shape.clone(),
                got: up.shape.clone(),
            });
        }
        let g_flat = gate.to_contiguous_vec()?;
        let u_flat = up.to_contiguous_vec()?;
        let out_data: Vec<f32> = g_flat
            .iter()
            .zip(u_flat.iter())
            .map(|(&g, &u)| {
                let gf = g as f64;
                let uf = u as f64;
                let sig = stable_sigmoid_f64(gf);
                ((gf * sig) * uf) as f32
            })
            .collect();
        Self::from_vec(gate.shape.clone(), out_data)
    }

    /// PyTorch `nn.Linear` projection: `input [..., K]`, `weight [N, K]`, optional `bias [N]` -> `[..., N]`.
    pub fn linear(&self, weight: &Self, bias: Option<&Self>) -> Result<Self, EvalError> {
        if self.rank() == 0 {
            return Err(EvalError::RankMismatch {
                expected: 1,
                got: 0,
            });
        }
        if weight.rank() != 2 {
            return Err(EvalError::RankMismatch {
                expected: 2,
                got: weight.rank(),
            });
        }
        let k = self.shape[self.rank() - 1];
        let n = weight.shape[0];
        if weight.shape[1] != k {
            return Err(EvalError::ShapeMismatch {
                expected: vec![n, k],
                got: weight.shape.clone(),
            });
        }
        let b_flat = if let Some(b) = bias {
            if b.rank() != 1 {
                return Err(EvalError::RankMismatch {
                    expected: 1,
                    got: b.rank(),
                });
            }
            if b.shape[0] != n {
                return Err(EvalError::ShapeMismatch {
                    expected: vec![n],
                    got: b.shape.clone(),
                });
            }
            Some(b.to_contiguous_vec()?)
        } else {
            None
        };

        let mut out_shape = self.shape[..self.rank() - 1].to_vec();
        out_shape.push(n);

        let num_rows: usize = self.shape[..self.rank() - 1].iter().product();
        if num_rows == 0 || n == 0 {
            return Self::from_vec(out_shape, Vec::new());
        }

        let x_flat = self.to_contiguous_vec()?;
        let w_flat = weight.to_contiguous_vec()?;
        let mut out_data = vec![0.0f32; num_rows * n];

        for r in 0..num_rows {
            let x_row = &x_flat[r * k..(r + 1) * k];
            let out_row = &mut out_data[r * n..(r + 1) * n];
            for (o, slot) in out_row.iter_mut().enumerate() {
                let w_row = &w_flat[o * k..(o + 1) * k];
                let mut acc = 0.0f64;
                for (&xv, &wv) in x_row.iter().zip(w_row.iter()) {
                    acc += (xv as f64) * (wv as f64);
                }
                if let Some(ref bv) = b_flat {
                    acc += bv[o] as f64;
                }
                *slot = acc as f32;
            }
        }

        Self::from_vec(out_shape, out_data)
    }
}

impl DenseTensor<f64> {
    pub fn matmul(&self, other: &Self) -> Result<Self, EvalError> {
        match (self.rank(), other.rank()) {
            (2, 2) => {
                let m = self.shape[0];
                let k = self.shape[1];
                let k2 = other.shape[0];
                let n = other.shape[1];

                if k != k2 {
                    return Err(EvalError::ShapeMismatch {
                        expected: vec![m, k],
                        got: vec![k2, n],
                    });
                }

                let mut out_data = vec![0.0f64; m * n];
                for i in 0..m {
                    for kk in 0..k {
                        let a_val = self.data[i * self.strides[0] + kk * self.strides[1]];
                        for j in 0..n {
                            out_data[i * n + j] += a_val * other.data[kk * other.strides[0] + j * other.strides[1]];
                        }
                    }
                }
                Self::from_vec(vec![m, n], out_data)
            }
            (3, 3) => {
                let b = self.shape[0];
                let m = self.shape[1];
                let k = self.shape[2];
                let b2 = other.shape[0];
                let k2 = other.shape[1];
                let n = other.shape[2];

                if b != b2 || k != k2 {
                    return Err(EvalError::ShapeMismatch {
                        expected: vec![b, m, k],
                        got: vec![b2, k2, n],
                    });
                }

                let mut out_data = vec![0.0f64; b * m * n];
                for batch in 0..b {
                    let a_batch_off = batch * self.strides[0];
                    let b_batch_off = batch * other.strides[0];
                    let out_batch_off = batch * m * n;

                    for i in 0..m {
                        for kk in 0..k {
                            let a_val = self.data[a_batch_off + i * self.strides[1] + kk * self.strides[2]];
                            for j in 0..n {
                                out_data[out_batch_off + i * n + j] +=
                                    a_val * other.data[b_batch_off + kk * other.strides[1] + j * other.strides[2]];
                            }
                        }
                    }
                }
                Self::from_vec(vec![b, m, n], out_data)
            }
            _ => Err(EvalError::UnsupportedMatMulRanks {
                lhs: self.shape.clone(),
                rhs: other.shape.clone(),
            }),
        }
    }

    #[allow(clippy::needless_range_loop)]
    pub fn transpose(&self, perm: &[usize]) -> Result<Self, EvalError> {
        let rank = self.rank();
        if perm.len() != rank {
            return Err(EvalError::InvalidPermutation {
                rank,
                perm: perm.to_vec(),
                reason: "Permutation length must equal tensor rank".into(),
            });
        }
        let mut seen = vec![false; rank];
        for &p in perm {
            if p >= rank || seen[p] {
                return Err(EvalError::InvalidPermutation {
                    rank,
                    perm: perm.to_vec(),
                    reason: "Permutation must contain distinct indices in 0..rank-1".into(),
                });
            }
            seen[p] = true;
        }

        let out_shape: Vec<usize> = perm.iter().map(|&p| self.shape[p]).collect();
        let total_len: usize = out_shape.iter().product();
        let mut out_data = vec![0.0f64; total_len];
        let out_strides = Self::compute_contiguous_strides(&out_shape);

        for out_idx in 0..total_len {
            let mut rem = out_idx;
            let mut in_coords = vec![0; rank];
            for (dim_pos, &out_stride) in out_strides.iter().enumerate() {
                let coord = rem / out_stride;
                rem %= out_stride;
                in_coords[perm[dim_pos]] = coord;
            }
            let in_offset = self.offset(&in_coords)?;
            out_data[out_idx] = self.data[in_offset];
        }

        Self::from_vec(out_shape, out_data)
    }

    pub fn scale(&self, factor: f64) -> Self {
        let out_data: Vec<f64> = self.data.iter().map(|&x| x * factor).collect();
        Self {
            shape: self.shape.clone(),
            strides: self.strides.clone(),
            data: out_data,
        }
    }

    #[allow(clippy::needless_range_loop)]
    pub fn add(&self, other: &Self) -> Result<Self, EvalError> {
        if self.shape == other.shape {
            let total_len: usize = if self.shape.is_empty() {
                0
            } else {
                self.shape.iter().product()
            };
            let contig = Self::compute_contiguous_strides(&self.shape);
            if self.strides == contig
                && other.strides == contig
                && self.data.len() == total_len
                && other.data.len() == total_len
            {
                let out_data: Vec<f64> = self
                    .data
                    .iter()
                    .zip(&other.data)
                    .map(|(&a, &b)| a + b)
                    .collect();
                return Self::from_vec(self.shape.clone(), out_data);
            }

            let rank = self.rank();
            let mut out_data = vec![0.0f64; total_len];
            for out_idx in 0..total_len {
                let mut rem = out_idx;
                let mut coords = vec![0; rank];
                for (dim_pos, &out_stride) in contig.iter().enumerate() {
                    if let Some(q) = rem.checked_div(out_stride) {
                        coords[dim_pos] = q;
                        rem %= out_stride;
                    } else {
                        coords[dim_pos] = 0;
                    }
                }
                out_data[out_idx] = self.get(&coords)? + other.get(&coords)?;
            }
            return Self::from_vec(self.shape.clone(), out_data);
        }

        let rank_a = self.rank();
        let rank_b = other.rank();
        let max_rank = rank_a.max(rank_b);

        let mut out_shape = vec![0; max_rank];
        for i in 0..max_rank {
            let dim_a = if i < max_rank - rank_a {
                1
            } else {
                self.shape[i - (max_rank - rank_a)]
            };
            let dim_b = if i < max_rank - rank_b {
                1
            } else {
                other.shape[i - (max_rank - rank_b)]
            };

            if dim_a == dim_b {
                out_shape[i] = dim_a;
            } else if dim_a == 1 {
                out_shape[i] = dim_b;
            } else if dim_b == 1 {
                out_shape[i] = dim_a;
            } else {
                return Err(EvalError::BroadcastIncompatible {
                    lhs: self.shape.clone(),
                    rhs: other.shape.clone(),
                });
            }
        }

        let total_len: usize = if out_shape.is_empty() {
            0
        } else {
            out_shape.iter().product()
        };
        let mut out_data = vec![0.0f64; total_len];
        let out_strides = Self::compute_contiguous_strides(&out_shape);

        for out_idx in 0..total_len {
            let mut rem = out_idx;
            let mut coords_a = Vec::with_capacity(rank_a);
            let mut coords_b = Vec::with_capacity(rank_b);

            for (dim_pos, &out_stride) in out_strides.iter().enumerate() {
                let coord = if let Some(c) = rem.checked_div(out_stride) {
                    rem %= out_stride;
                    c
                } else {
                    0
                };

                if dim_pos >= max_rank - rank_a {
                    let a_dim_idx = dim_pos - (max_rank - rank_a);
                    coords_a.push(if self.shape[a_dim_idx] == 1 { 0 } else { coord });
                }
                if dim_pos >= max_rank - rank_b {
                    let b_dim_idx = dim_pos - (max_rank - rank_b);
                    coords_b.push(if other.shape[b_dim_idx] == 1 { 0 } else { coord });
                }
            }

            let val_a = self.get(&coords_a)?;
            let val_b = other.get(&coords_b)?;
            out_data[out_idx] = val_a + val_b;
        }

        Self::from_vec(out_shape, out_data)
    }

    pub fn softmax(&self, axis: usize) -> Result<Self, EvalError> {
        let rank = self.rank();
        if axis >= rank {
            return Err(EvalError::InvalidAxis { axis, rank });
        }
        if self.strides.len() != rank {
            return Err(EvalError::RankMismatch {
                expected: rank,
                got: self.strides.len(),
            });
        }

        let total_len: usize = self.shape.iter().product();
        if total_len == 0 {
            return Self::from_vec(self.shape.clone(), Vec::new());
        }

        let axis_len = self.shape[axis];
        let outer_shape = &self.shape[0..axis];
        let inner_shape = &self.shape[axis + 1..rank];
        let outer_len: usize = outer_shape.iter().product();
        let inner_len: usize = inner_shape.iter().product();
        let outer_contig = Self::compute_contiguous_strides(outer_shape);
        let inner_contig = Self::compute_contiguous_strides(inner_shape);
        let axis_in_stride = self.strides[axis];

        let mut out_data = vec![0.0f64; total_len];

        for o in 0..outer_len {
            let mut rem_o = o;
            let mut in_outer_off: usize = 0;
            for (d, &os) in outer_contig.iter().enumerate() {
                let c = rem_o / os;
                rem_o %= os;
                in_outer_off = in_outer_off
                    .checked_add(c.checked_mul(self.strides[d]).ok_or_else(|| {
                        EvalError::IndexOutOfBounds {
                            indices: vec![c],
                            shape: self.shape.clone(),
                        }
                    })?)
                    .ok_or_else(|| EvalError::IndexOutOfBounds {
                        indices: vec![c],
                        shape: self.shape.clone(),
                    })?;
            }

            for i in 0..inner_len {
                let mut rem_i = i;
                let mut in_inner_off: usize = 0;
                for (d, &is) in inner_contig.iter().enumerate() {
                    let c = rem_i / is;
                    rem_i %= is;
                    let stride = self.strides[axis + 1 + d];
                    in_inner_off = in_inner_off
                        .checked_add(c.checked_mul(stride).ok_or_else(|| {
                            EvalError::IndexOutOfBounds {
                                indices: vec![c],
                                shape: self.shape.clone(),
                            }
                        })?)
                        .ok_or_else(|| EvalError::IndexOutOfBounds {
                            indices: vec![c],
                            shape: self.shape.clone(),
                        })?;
                }

                let base_in = in_outer_off.checked_add(in_inner_off).ok_or_else(|| {
                    EvalError::IndexOutOfBounds {
                        indices: Vec::new(),
                        shape: self.shape.clone(),
                    }
                })?;

                let mut max_val = f64::NEG_INFINITY;
                for a in 0..axis_len {
                    let in_idx = a
                        .checked_mul(axis_in_stride)
                        .and_then(|s| base_in.checked_add(s))
                        .ok_or_else(|| EvalError::IndexOutOfBounds {
                            indices: vec![a],
                            shape: self.shape.clone(),
                        })?;
                    if in_idx >= self.data.len() {
                        return Err(EvalError::IndexOutOfBounds {
                            indices: vec![a],
                            shape: self.shape.clone(),
                        });
                    }
                    let val = self.data[in_idx];
                    if val > max_val {
                        max_val = val;
                    }
                }

                let mut sum_exp = 0.0f64;
                for a in 0..axis_len {
                    let in_idx = base_in + a * axis_in_stride;
                    let out_idx = o * (axis_len * inner_len) + a * inner_len + i;
                    let exp_val = (self.data[in_idx] - max_val).exp();
                    out_data[out_idx] = exp_val;
                    sum_exp += exp_val;
                }

                let inv_sum = 1.0f64 / sum_exp;
                for a in 0..axis_len {
                    let out_idx = o * (axis_len * inner_len) + a * inner_len + i;
                    out_data[out_idx] *= inv_sum;
                }
            }
        }

        Self::from_vec(self.shape.clone(), out_data)
    }

    pub fn scaled_dot_product_attention(
        q: &Self,
        k: &Self,
        v: &Self,
        scale: f64,
    ) -> Result<Self, EvalError> {
        if q.rank() != 3 || k.rank() != 3 || v.rank() != 3 {
            return Err(EvalError::RankMismatch {
                expected: 3,
                got: q.rank(),
            });
        }
        let k_t = k.transpose(&[0, 2, 1])?;
        let scores = q.matmul(&k_t)?;
        let scaled_scores = scores.scale(scale);
        let weights = scaled_scores.softmax(2)?;
        let out = weights.matmul(v)?;
        Ok(out)
    }

    /// Root-Mean-Square Layer Normalization over the last dimension (`[..., D]` with weight `[D]`).
    /// Uses overflow-safe `f64` mean-square normalization.
    pub fn rms_norm(&self, weight: &Self, eps: f64) -> Result<Self, EvalError> {
        if self.rank() == 0 {
            return Err(EvalError::RankMismatch {
                expected: 1,
                got: 0,
            });
        }
        if weight.rank() != 1 {
            return Err(EvalError::RankMismatch {
                expected: 1,
                got: weight.rank(),
            });
        }
        let d = self.shape[self.rank() - 1];
        if weight.shape[0] != d {
            return Err(EvalError::ShapeMismatch {
                expected: vec![d],
                got: weight.shape.clone(),
            });
        }
        if !eps.is_finite() || eps <= 0.0 {
            return Err(EvalError::NonFiniteValue {
                desc: format!("RmsNorm epsilon must be finite and > 0.0, got {eps:?}"),
            });
        }

        let x_flat = self.to_contiguous_vec()?;
        let w_flat = weight.to_contiguous_vec()?;
        if x_flat.is_empty() || d == 0 {
            return Self::from_vec(self.shape.clone(), Vec::new());
        }

        let num_rows = x_flat.len() / d;
        let d_f64 = d as f64;
        let mut out_data = vec![0.0f64; x_flat.len()];

        for r in 0..num_rows {
            let base = r * d;
            let row = &x_flat[base..base + d];
            let max_abs = row.iter().fold(0.0f64, |acc, &v| acc.max(v.abs()));
            if max_abs > 1e150 && max_abs.is_finite() {
                let inv_m = 1.0 / max_abs;
                let mut sum_sq_scaled = 0.0f64;
                for &val in row {
                    let s = val * inv_m;
                    sum_sq_scaled += s * s;
                }
                let denom_scaled = (sum_sq_scaled / d_f64 + eps * inv_m * inv_m).sqrt();
                for (i, &val) in row.iter().enumerate() {
                    out_data[base + i] = ((val * inv_m) / denom_scaled) * w_flat[i];
                }
            } else {
                let mut sum_sq = 0.0f64;
                for &val in row {
                    sum_sq += val * val;
                }
                let rrms = (sum_sq / d_f64 + eps).sqrt().recip();
                for (i, &val) in row.iter().enumerate() {
                    out_data[base + i] = (val * rrms) * w_flat[i];
                }
            }
        }

        Self::from_vec(self.shape.clone(), out_data)
    }

    /// SwiGLU gated activation: `SwiGLU(gate, up) = (gate * sigmoid(gate)) * up`
    /// using branch-guarded overflow-safe `f64` sigmoid.
    pub fn swiglu(gate: &Self, up: &Self) -> Result<Self, EvalError> {
        if gate.shape != up.shape {
            return Err(EvalError::ShapeMismatch {
                expected: gate.shape.clone(),
                got: up.shape.clone(),
            });
        }
        let g_flat = gate.to_contiguous_vec()?;
        let u_flat = up.to_contiguous_vec()?;
        let out_data: Vec<f64> = g_flat
            .iter()
            .zip(u_flat.iter())
            .map(|(&g, &u)| {
                let sig = stable_sigmoid_f64(g);
                (g * sig) * u
            })
            .collect();
        Self::from_vec(gate.shape.clone(), out_data)
    }

    /// PyTorch `nn.Linear` projection: `input [..., K]`, `weight [N, K]`, optional `bias [N]` -> `[..., N]`.
    pub fn linear(&self, weight: &Self, bias: Option<&Self>) -> Result<Self, EvalError> {
        if self.rank() == 0 {
            return Err(EvalError::RankMismatch {
                expected: 1,
                got: 0,
            });
        }
        if weight.rank() != 2 {
            return Err(EvalError::RankMismatch {
                expected: 2,
                got: weight.rank(),
            });
        }
        let k = self.shape[self.rank() - 1];
        let n = weight.shape[0];
        if weight.shape[1] != k {
            return Err(EvalError::ShapeMismatch {
                expected: vec![n, k],
                got: weight.shape.clone(),
            });
        }
        let b_flat = if let Some(b) = bias {
            if b.rank() != 1 {
                return Err(EvalError::RankMismatch {
                    expected: 1,
                    got: b.rank(),
                });
            }
            if b.shape[0] != n {
                return Err(EvalError::ShapeMismatch {
                    expected: vec![n],
                    got: b.shape.clone(),
                });
            }
            Some(b.to_contiguous_vec()?)
        } else {
            None
        };

        let mut out_shape = self.shape[..self.rank() - 1].to_vec();
        out_shape.push(n);

        let num_rows: usize = self.shape[..self.rank() - 1].iter().product();
        if num_rows == 0 || n == 0 {
            return Self::from_vec(out_shape, Vec::new());
        }

        let x_flat = self.to_contiguous_vec()?;
        let w_flat = weight.to_contiguous_vec()?;
        let mut out_data = vec![0.0f64; num_rows * n];

        for r in 0..num_rows {
            let x_row = &x_flat[r * k..(r + 1) * k];
            let out_row = &mut out_data[r * n..(r + 1) * n];
            for (o, slot) in out_row.iter_mut().enumerate() {
                let w_row = &w_flat[o * k..(o + 1) * k];
                let mut acc = 0.0f64;
                for (&xv, &wv) in x_row.iter().zip(w_row.iter()) {
                    acc += xv * wv;
                }
                if let Some(ref bv) = b_flat {
                    acc += bv[o];
                }
                *slot = acc;
            }
        }

        Self::from_vec(out_shape, out_data)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dim_expr_max_simplifications() {
        let one = DimExpr::Lit(1);
        let x = DimExpr::Sym("X".to_string());
        let y = DimExpr::Sym("Y".to_string());

        // max(1, x) -> x
        let max_1_x = DimExpr::max(one.clone(), x.clone()).simplify();
        assert_eq!(max_1_x, x);

        // max(x, 1) -> x
        let max_x_1 = DimExpr::max(x.clone(), one.clone()).simplify();
        assert_eq!(max_x_1, x);

        // max(x, x) -> x
        let max_x_x = DimExpr::max(x.clone(), x.clone()).simplify();
        assert_eq!(max_x_x, x);

        // max(2, 5) -> 5
        let max_lit = DimExpr::max(DimExpr::Lit(2), DimExpr::Lit(5)).simplify();
        assert_eq!(max_lit, DimExpr::Lit(5));

        // max(x, y) stays max(x, y)
        let max_x_y = DimExpr::max(x.clone(), y.clone()).simplify();
        assert_eq!(
            max_x_y,
            DimExpr::Max(Box::new(x.clone()), Box::new(y.clone()))
        );
    }

    #[test]
    fn test_dim_expr_max_eval_and_smt() {
        let x = DimExpr::Sym("X".to_string());
        let y = DimExpr::Sym("Y".to_string());
        let max_expr = DimExpr::max(x.clone(), y.clone());

        let mut env = BTreeMap::new();
        env.insert("X".to_string(), 12);
        env.insert("Y".to_string(), 42);
        assert_eq!(max_expr.eval(&env).unwrap(), 42);

        let smt = max_expr.to_smtlib2();
        assert_eq!(smt, "(ite (>= X Y) X Y)");
        assert_eq!(format!("{max_expr}"), "max(X, Y)");
    }

    #[test]
    fn test_broadcast_symbolic_max_dimension() {
        let lhs = VerifiedTensorType::new(
            vec![DimExpr::Sym("A".into()), DimExpr::Lit(1)],
            ElemKind::F32,
        );
        let rhs = VerifiedTensorType::new(
            vec![DimExpr::Sym("B".into()), DimExpr::Lit(10)],
            ElemKind::F32,
        );
        let op = TensorOp::Broadcast { lhs, rhs };
        let (out_ty, obligations) = ShapeVerifier::derive_obligations(0, &op).unwrap();

        // Second dim broadcast: max(1, 10) -> 10
        assert_eq!(out_ty.shape[1], DimExpr::Lit(10));
        // First dim broadcast: max(A, B)
        assert_eq!(
            out_ty.shape[0],
            DimExpr::Max(Box::new(DimExpr::Sym("A".into())), Box::new(DimExpr::Sym("B".into())))
        );
        assert_eq!(obligations.len(), 2);
    }
}
