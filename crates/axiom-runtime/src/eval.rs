#![forbid(unsafe_code)]

use crate::heap::{
    parse_strict_u64_str, CellSlot, FbipHeap, HeapAddr, HeapError, ReuseToken, StrHandle, VecHandle,
};
use crate::region::LinearRegion;
use crate::telemetry::MemoryTelemetry;
pub use crate::value::RuntimeValue;
use axiom_codec::wire::ast::{split_generic_header, WireDecl, WireExpr, WireFunc, WireModule};
use std::collections::{BTreeMap, VecDeque};

/// Deterministic offline capability hooks for WASI 0.2 intrinsics in `WireInterpreter`.
/// Default-deny: unconfigured filesystem/network targets return `Err(404)` without touching host I/O.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WasiRuntimeHooks {
    pub fs_files: BTreeMap<String, String>,
    pub http_get_routes: BTreeMap<String, String>,
    pub http_post_routes: BTreeMap<String, String>,
    pub http_post_log: Vec<(String, String)>,
    pub stdout_log: Vec<String>,
    pub stdin_lines: VecDeque<String>,
    pub clock_ms: u64,
}

/// Comprehensive runtime evaluation error taxonomy.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum EvalError {
    #[error("Unbound variable at de Bruijn index {index} (current depth {depth})")]
    UnboundVariable { index: u32, depth: usize },

    #[error("Undefined free variable: '{0}'")]
    UndefinedFreeVar(String),

    #[error("Undefined function: '{0}'")]
    UndefinedFunction(String),

    #[error("Undefined type: '{0}'")]
    UndefinedType(String),

    #[error("Undefined field '{field}' on type '{type_name}'")]
    UndefinedField { type_name: String, field: String },

    #[error("Invalid field access on non-aggregate value: {type_found}, field: '{field}'")]
    InvalidFieldAccess { type_found: String, field: String },

    #[error("Type mismatch: expected {expected}, found {found}")]
    TypeMismatch { expected: String, found: String },

    #[error("Arity mismatch for '{func}': expected {expected}, found {found}")]
    ArityMismatch {
        func: String,
        expected: usize,
        found: usize,
    },

    #[error("Division by zero")]
    DivisionByZero,

    #[error("Call stack overflow (limit {limit} exceeded)")]
    StackOverflow { limit: usize },

    #[error("Loop iteration limit exceeded ({limit} iterations)")]
    LoopLimitExceeded { limit: usize },

    #[error("Invalid heap address: {0:?}")]
    InvalidHeapAddr(HeapAddr),

    #[error("Use of freed or unallocated cell: {0:?}")]
    FreedCellAccess(HeapAddr),

    #[error("Stale handle access in region '{region}': {details}")]
    StaleHandle { region: String, details: String },

    #[error("Region out of memory: '{region}'")]
    RegionOom { region: String },

    #[error("Undefined region: '{0}'")]
    UndefinedRegion(String),

    #[error("Evaluation error: {0}")]
    Custom(String),

    #[error("Layout mismatch during constructor reuse: expected {expected} fields for '{ctor}', got {actual} at {addr:?}")]
    LayoutMismatch {
        addr: HeapAddr,
        ctor: String,
        expected: usize,
        actual: usize,
    },

    #[error("Stale or invalid Vec handle: {0:?}")]
    StaleVecHandle(VecHandle),

    #[error("Stale or invalid Str handle: {0:?}")]
    StaleStrHandle(StrHandle),

    #[error("{kind} index {index} out of bounds (len = {len})")]
    IndexOutOfBounds {
        kind: String,
        index: usize,
        len: usize,
    },

    #[error("Invalid UTF-8 char boundary at byte offset {index} (len = {len})")]
    InvalidUtf8Boundary { index: usize, len: usize },

    #[error("{kind} capacity exceeded: requested {requested}, max allowed {max_allowed}")]
    CapacityExceeded {
        kind: String,
        requested: usize,
        max_allowed: usize,
    },

    #[error("Capability denied for '{intrinsic}': required Cap<\"{required}\">, found '{found}'")]
    CapabilityDenied {
        intrinsic: String,
        required: String,
        found: String,
    },

    #[error("Cannot mutate shared {kind} handle at index {index} (rc = {rc} > 1)")]
    SharedMutation {
        kind: String,
        index: u32,
        rc: usize,
    },
}

impl From<HeapError> for EvalError {
    fn from(err: HeapError) -> Self {
        match err {
            HeapError::LayoutMismatch {
                addr,
                ctor,
                expected,
                actual,
            } => EvalError::LayoutMismatch {
                addr,
                ctor,
                expected,
                actual,
            },
            HeapError::InvalidAddress(a) => EvalError::InvalidHeapAddr(HeapAddr(a)),
            HeapError::UseAfterFree(a) => EvalError::FreedCellAccess(a),
            HeapError::DoubleReuse(a) => {
                EvalError::Custom(format!("Double reuse detected at {a:?}"))
            }
            HeapError::FieldOutOfBounds {
                addr,
                ctor,
                field_idx,
                field_count,
            } => EvalError::Custom(format!(
                "Field index {field_idx} out of bounds for '{ctor}' with {field_count} fields at {addr:?}"
            )),
            HeapError::MemoryLeak { live_cells } => {
                EvalError::Custom(format!("Memory leak detected: {live_cells} live cells"))
            }
            HeapError::StaleVecHandle(h) => EvalError::StaleVecHandle(h),
            HeapError::StaleStrHandle(h) => EvalError::StaleStrHandle(h),
            HeapError::SharedMutation {
                handle_kind,
                index,
                rc,
            } => EvalError::SharedMutation {
                kind: handle_kind.to_string(),
                index,
                rc,
            },
            HeapError::IndexOutOfBounds { kind, index, len } => EvalError::IndexOutOfBounds {
                kind: kind.to_string(),
                index,
                len,
            },
            HeapError::CapacityExceeded {
                kind,
                requested,
                max_allowed,
            } => EvalError::CapacityExceeded {
                kind: kind.to_string(),
                requested,
                max_allowed,
            },
            HeapError::InvalidUtf8Boundary { index, len } => {
                EvalError::InvalidUtf8Boundary { index, len }
            }
        }
    }
}

/// Lexical execution activation frame for de Bruijn indexed variables.
#[derive(Debug, Clone, Default)]
pub struct Frame {
    bindings: Vec<RuntimeValue>,
}

impl Frame {
    pub fn new() -> Self {
        Self {
            bindings: Vec::new(),
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            bindings: Vec::with_capacity(capacity),
        }
    }

    pub fn push(&mut self, val: RuntimeValue) {
        self.bindings.push(val);
    }

    pub fn pop(&mut self) -> Option<RuntimeValue> {
        self.bindings.pop()
    }

    pub fn depth(&self) -> usize {
        self.bindings.len()
    }

    /// Resolves de Bruijn index `idx`: 0 is top of stack, k is len - 1 - k.
    pub fn get(&self, idx: u32) -> Result<&RuntimeValue, EvalError> {
        let i = idx as usize;
        let len = self.bindings.len();
        if i < len {
            Ok(&self.bindings[len - 1 - i])
        } else {
            Err(EvalError::UnboundVariable {
                index: idx,
                depth: len,
            })
        }
    }

    pub fn get_mut(&mut self, idx: u32) -> Result<&mut RuntimeValue, EvalError> {
        let i = idx as usize;
        let len = self.bindings.len();
        if i < len {
            Ok(&mut self.bindings[len - 1 - i])
        } else {
            Err(EvalError::UnboundVariable {
                index: idx,
                depth: len,
            })
        }
    }
}

#[derive(Debug)]
enum EvalFlow {
    Val(RuntimeValue),
    Return(RuntimeValue),
}

impl EvalFlow {
    #[inline]
    fn into_value(self) -> RuntimeValue {
        match self {
            Self::Val(v) | Self::Return(v) => v,
        }
    }
}

macro_rules! eval_val {
    ($self:expr, $e:expr, $frame:expr) => {
        match $self.eval_expr_flow($e, $frame)? {
            EvalFlow::Val(v) => v,
            ret @ EvalFlow::Return(_) => return Ok(ret),
        }
    };
}

fn eval_sin_poly_f64(r: f64) -> f64 {
    let r2 = r * r;
    let s1 = f64::from_bits(0xBFC5555555555555);
    let s2 = f64::from_bits(0x3F81111111111111);
    let s3 = f64::from_bits(0xBF2A01A01A01A01A);
    let s4 = f64::from_bits(0x3EC71DE3A556C734);
    let s5 = f64::from_bits(0xBE5AE64567F544E4);
    let s6 = f64::from_bits(0x3DE6124613A86D09);
    let s7 = f64::from_bits(0xBD6AE7F3E733B81F);
    let s8 = f64::from_bits(0x3CE952C77030AD4A);
    let mut p = s7 + r2 * s8;
    p = s6 + r2 * p;
    p = s5 + r2 * p;
    p = s4 + r2 * p;
    p = s3 + r2 * p;
    p = s2 + r2 * p;
    p = s1 + r2 * p;
    r + r * (r2 * p)
}

fn eval_cos_poly_f64(r: f64) -> f64 {
    let r2 = r * r;
    let r4 = r2 * r2;
    let c2 = f64::from_bits(0x3FA5555555555555);
    let c3 = f64::from_bits(0xBF56C16C16C16C17);
    let c4 = f64::from_bits(0x3EFA01A01A01A01A);
    let c5 = f64::from_bits(0xBE927E4FB7789F5C);
    let c6 = f64::from_bits(0x3E21EED8EFF8D898);
    let c7 = f64::from_bits(0xBDA93974A8C07C9D);
    let c8 = f64::from_bits(0x3D2AE7F3E733B81F);
    let c9 = f64::from_bits(0xBCA6827863B97D97);
    let mut p = c8 + r2 * c9;
    p = c7 + r2 * p;
    p = c6 + r2 * p;
    p = c5 + r2 * p;
    p = c4 + r2 * p;
    p = c3 + r2 * p;
    p = c2 + r2 * p;
    (1.0_f64 - 0.5_f64 * r2) + r4 * p
}

/// Deterministic Cody-Waite IEEE-754 `f64` sine (`<= 1 ULP` cross-target parity).
pub fn deterministic_sin_f64(x: f64) -> f64 {
    if x.is_nan() || x.abs() > 1.0e15_f64 {
        return 0.0_f64;
    }
    let inv_pio2 = f64::from_bits(0x3FE45F306DC9C883);
    let pio2_1 = f64::from_bits(0x3FF921FB54000000);
    let pio2_2 = f64::from_bits(0x3E110B4610000000);
    let pio2_3 = f64::from_bits(0x3C5A62633145C06E);
    let kf = (x * inv_pio2 + 0.5_f64).floor();
    let q = (kf as i64) & 3;
    let r = ((x - kf * pio2_1) - kf * pio2_2) - kf * pio2_3;
    match q {
        0 => eval_sin_poly_f64(r),
        1 => eval_cos_poly_f64(r),
        2 => -eval_sin_poly_f64(r),
        _ => -eval_cos_poly_f64(r),
    }
}

/// Deterministic Cody-Waite IEEE-754 `f64` cosine (`<= 1 ULP` cross-target parity).
pub fn deterministic_cos_f64(x: f64) -> f64 {
    if x.is_nan() || x.abs() > 1.0e15_f64 {
        return 1.0_f64;
    }
    let inv_pio2 = f64::from_bits(0x3FE45F306DC9C883);
    let pio2_1 = f64::from_bits(0x3FF921FB54000000);
    let pio2_2 = f64::from_bits(0x3E110B4610000000);
    let pio2_3 = f64::from_bits(0x3C5A62633145C06E);
    let kf = (x * inv_pio2 + 0.5_f64).floor();
    let q = (kf as i64) & 3;
    let r = ((x - kf * pio2_1) - kf * pio2_2) - kf * pio2_3;
    match q {
        0 => eval_cos_poly_f64(r),
        1 => -eval_sin_poly_f64(r),
        2 => -eval_cos_poly_f64(r),
        _ => eval_sin_poly_f64(r),
    }
}

/// Deterministic Cody-Waite IEEE-754 `f64` exponential (`<= 1 ULP` cross-target parity).
pub fn deterministic_exp_f64(x: f64) -> f64 {
    if x.is_nan() {
        return 1.0_f64;
    }
    if x < -708.0_f64 {
        return 0.0_f64;
    }
    let xc = if x > 709.0_f64 { 709.0_f64 } else { x };
    let inv_ln2 = f64::from_bits(0x3FF71547652B82FE);
    let ln2_hi = f64::from_bits(0x3FE62E42FEFA0000);
    let ln2_lo = f64::from_bits(0x3D7CF79ABC9E3B3A);
    let kf = (xc * inv_ln2 + 0.5_f64).floor();
    let k = kf as i64;
    let r = (xc - kf * ln2_hi) - kf * ln2_lo;
    let r2 = r * r;
    let e2 = f64::from_bits(0x3FE0000000000000);
    let e3 = f64::from_bits(0x3FC5555555555555);
    let e4 = f64::from_bits(0x3FA5555555555555);
    let e5 = f64::from_bits(0x3F81111111111111);
    let e6 = f64::from_bits(0x3F56C16C16C16C17);
    let e7 = f64::from_bits(0x3F2A01A01A01A01A);
    let e8 = f64::from_bits(0x3EFA01A01A01A01A);
    let e9 = f64::from_bits(0x3EC71DE3A556C734);
    let e10 = f64::from_bits(0x3E927E4FB7789F5C);
    let e11 = f64::from_bits(0x3E5AE64567F544E4);
    let e12 = f64::from_bits(0x3E21EED8EFF8D898);
    let e13 = f64::from_bits(0x3DE6124613A86D09);
    let mut p = e12 + r * e13;
    p = e11 + r * p;
    p = e10 + r * p;
    p = e9 + r * p;
    p = e8 + r * p;
    p = e7 + r * p;
    p = e6 + r * p;
    p = e5 + r * p;
    p = e4 + r * p;
    p = e3 + r * p;
    p = e2 + r * p;
    let poly = (1.0_f64 + r) + r2 * p;
    let scale = f64::from_bits(((k + 1023) as u64) << 52);
    poly * scale
}

#[inline]
fn round_unit_channel_u8(c: f32) -> u32 {
    let clamped = if c > 0.0_f32 {
        if c < 1.0_f32 {
            c
        } else {
            1.0_f32
        }
    } else {
        0.0_f32
    };
    let s = clamped * 255.0_f32;
    let rne = (s + 8_388_608.0_f32) - 8_388_608.0_f32;
    rne as u32
}

#[inline]
fn pack_bgra8_f32_scalar(r: f32, g: f32, b: f32, a: f32) -> u32 {
    let rb = round_unit_channel_u8(r);
    let gb = round_unit_channel_u8(g);
    let bb = round_unit_channel_u8(b);
    let ab = round_unit_channel_u8(a);
    (ab << 24) | (rb << 16) | (gb << 8) | bb
}

/// AST Interpreter executing Perceus-transformed `WireModule` functions.
pub struct WireInterpreter<'a> {
    pub module: &'a WireModule,
    pub heap: FbipHeap,
    pub regions: BTreeMap<String, LinearRegion>,
    pub linear_mem: Vec<u64>,
    pub wasi: WasiRuntimeHooks,
    type_defs: BTreeMap<String, Vec<(String, String)>>,
    func_defs: BTreeMap<String, &'a WireFunc>,
    call_stack_depth: usize,
    max_stack_depth: usize,
    max_loop_iterations: usize,
}

impl<'a> WireInterpreter<'a> {
    pub const DEFAULT_MAX_STACK_DEPTH: usize = 10_000;
    pub const DEFAULT_MAX_LOOP_ITERATIONS: usize = 1_000_000;
    pub const LINEAR_MEM_WORDS: usize = 65_536;

    pub fn new(module: &'a WireModule) -> Self {
        let mut type_defs = BTreeMap::new();
        let mut func_defs = BTreeMap::new();

        for decl in &module.decls {
            match decl {
                WireDecl::TypeDef { name, fields } => {
                    type_defs.insert(name.clone(), fields.clone());
                }
                WireDecl::Func(f) => {
                    func_defs.insert(f.name.clone(), f);
                }
                WireDecl::EffectDef { .. } => {}
            }
        }

        Self {
            module,
            heap: FbipHeap::new(),
            regions: BTreeMap::new(),
            linear_mem: Vec::new(),
            wasi: WasiRuntimeHooks::default(),
            type_defs,
            func_defs,
            call_stack_depth: 0,
            max_stack_depth: Self::DEFAULT_MAX_STACK_DEPTH,
            max_loop_iterations: Self::DEFAULT_MAX_LOOP_ITERATIONS,
        }
    }

    pub fn with_heap(mut self, heap: FbipHeap) -> Self {
        self.heap = heap;
        self
    }

    pub fn with_wasi_hooks(mut self, wasi: WasiRuntimeHooks) -> Self {
        self.wasi = wasi;
        self
    }

    #[inline]
    fn ensure_linear_mem(&mut self) {
        if self.linear_mem.len() < Self::LINEAR_MEM_WORDS {
            self.linear_mem.resize(Self::LINEAR_MEM_WORDS, 0u64);
        }
    }

    pub fn write_mem_u64(&mut self, idx: usize, val: u64) {
        self.ensure_linear_mem();
        self.linear_mem[idx & (Self::LINEAR_MEM_WORDS - 1)] = val;
    }

    pub fn read_mem_u64(&self, idx: usize) -> u64 {
        let slot = idx & (Self::LINEAR_MEM_WORDS - 1);
        self.linear_mem.get(slot).copied().unwrap_or(0u64)
    }

    pub fn reset_memory(&mut self) {
        self.linear_mem.fill(0u64);
    }

    #[inline(never)]
    fn eval_missing_func(
        &mut self,
        name: &str,
        args: &[RuntimeValue],
    ) -> Result<RuntimeValue, EvalError> {
        if let Some(res) = self.try_eval_builtin_intrinsic(name, args)? {
            return Ok(res);
        }
        Err(EvalError::UndefinedFunction(name.to_string()))
    }

    #[inline(never)]
    fn check_extern_builtin(
        &mut self,
        name: &str,
        body: &WireExpr,
        args: &[RuntimeValue],
    ) -> Result<Option<RuntimeValue>, EvalError> {
        let is_ext = matches!(body, WireExpr::FreeVar(s) if s == "extern_import")
            || matches!(body, WireExpr::Call(s, _) if s == "extern_import");
        if is_ext {
            return self.try_eval_builtin_intrinsic(name, args);
        }
        Ok(None)
    }

    /// Evaluates a function by name with the given arguments.
    #[inline(never)]
    pub fn eval_func(
        &mut self,
        name: &str,
        args: Vec<RuntimeValue>,
    ) -> Result<RuntimeValue, EvalError> {
        let Some(func) = self.func_defs.get(name).copied() else {
            return self.eval_missing_func(name, &args);
        };

        if matches!(&func.body, WireExpr::FreeVar(_) | WireExpr::Call(_, _)) {
            if let Some(res) = self.check_extern_builtin(name, &func.body, &args)? {
                return Ok(res);
            }
        }

        if args.len() != func.params.len() {
            return Err(EvalError::ArityMismatch {
                func: name.to_string(),
                expected: func.params.len(),
                found: args.len(),
            });
        }

        if self.call_stack_depth >= self.max_stack_depth {
            return Err(EvalError::StackOverflow {
                limit: self.max_stack_depth,
            });
        }

        self.call_stack_depth += 1;
        let mut frame = Frame::with_capacity(args.len());
        for arg in args {
            frame.push(arg);
        }

        let result = self.eval_expr_flow(&func.body, &mut frame).map(EvalFlow::into_value);
        self.call_stack_depth -= 1;
        result
    }

    /// Evaluates a function and captures the exact delta memory telemetry incurred during execution.
    pub fn eval_func_with_telemetry(
        &mut self,
        name: &str,
        args: Vec<RuntimeValue>,
    ) -> Result<(RuntimeValue, MemoryTelemetry), EvalError> {
        let baseline = self.heap.telemetry();
        let val = self.eval_func(name, args)?;
        let final_tel = self.heap.telemetry();
        let delta = final_tel.diff(&baseline);
        Ok((val, delta))
    }

    /// Evaluates a `WireExpr` in the context of the given activation frame.
    pub fn eval_expr(
        &mut self,
        expr: &WireExpr,
        frame: &mut Frame,
    ) -> Result<RuntimeValue, EvalError> {
        self.eval_expr_flow(expr, frame).map(EvalFlow::into_value)
    }

    fn eval_expr_flow(
        &mut self,
        expr: &WireExpr,
        frame: &mut Frame,
    ) -> Result<EvalFlow, EvalError> {
        match expr {
            WireExpr::ConstI64(n) => Ok(EvalFlow::Val(RuntimeValue::I64(*n))),
            WireExpr::ConstU64(n) => Ok(EvalFlow::Val(RuntimeValue::U64(*n))),
            WireExpr::ConstF64(bits) => Ok(EvalFlow::Val(RuntimeValue::F64(*bits))),
            WireExpr::ConstBool(b) => Ok(EvalFlow::Val(RuntimeValue::Bool(*b))),
            WireExpr::ConstUnit => Ok(EvalFlow::Val(RuntimeValue::Unit)),
            WireExpr::StringLit(s) => Ok(EvalFlow::Val(RuntimeValue::String(s.clone()))),

            WireExpr::Var(idx) => frame.get(*idx).cloned().map(EvalFlow::Val),
            WireExpr::FreeVar(name) => Err(EvalError::UndefinedFreeVar(name.clone())),

            WireExpr::Let(_, _) | WireExpr::LetMut(_, _) | WireExpr::AssignMut(_, _, _) => {
                let saved_depth = frame.depth();
                let mut cursor = expr;
                loop {
                    match cursor {
                        WireExpr::Let(val_expr, body_expr)
                        | WireExpr::LetMut(val_expr, body_expr) => {
                            let val = match self.eval_expr_flow(val_expr, frame) {
                                Ok(EvalFlow::Val(v)) => v,
                                other => {
                                    frame.bindings.truncate(saved_depth);
                                    return other;
                                }
                            };
                            frame.push(val);
                            cursor = body_expr;
                        }
                        WireExpr::AssignMut(idx, val_expr, body_expr) => {
                            let new_val = match self.eval_expr_flow(val_expr, frame) {
                                Ok(EvalFlow::Val(v)) => v,
                                other => {
                                    frame.bindings.truncate(saved_depth);
                                    return other;
                                }
                            };
                            match frame.get_mut(*idx) {
                                Ok(target) => *target = new_val,
                                Err(e) => {
                                    frame.bindings.truncate(saved_depth);
                                    return Err(e);
                                }
                            }
                            cursor = body_expr;
                        }
                        other => {
                            let res = self.eval_expr_flow(other, frame);
                            frame.bindings.truncate(saved_depth);
                            return res;
                        }
                    }
                }
            }

            WireExpr::Block(stmts) => {
                if stmts.is_empty() {
                    return Ok(EvalFlow::Val(RuntimeValue::Unit));
                }
                let mut last = RuntimeValue::Unit;
                for stmt in stmts {
                    match self.eval_expr_flow(stmt, frame)? {
                        EvalFlow::Val(v) => last = v,
                        ret @ EvalFlow::Return(_) => return Ok(ret),
                    }
                }
                Ok(EvalFlow::Val(last))
            }

            WireExpr::Ret(inner) => {
                let val = eval_val!(self, inner, frame);
                Ok(EvalFlow::Return(val))
            }

            WireExpr::Gamma(cond, then_b, else_b) => {
                let c = eval_val!(self, cond, frame);
                let cond_bool = match c {
                    RuntimeValue::Bool(b) => b,
                    RuntimeValue::I64(n) => n != 0,
                    RuntimeValue::U64(n) => n != 0,
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "bool".into(),
                            found: other.type_name().into(),
                        })
                    }
                };
                if cond_bool {
                    self.eval_expr_flow(then_b, frame)
                } else {
                    self.eval_expr_flow(else_b, frame)
                }
            }

            WireExpr::Call(callee, args) => {
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(eval_val!(self, a, frame));
                }

                if self.type_defs.contains_key(callee) {
                    let addr = self.heap.alloc_ctor(callee.clone(), eval_args);
                    return Ok(EvalFlow::Val(RuntimeValue::HeapPtr(addr)));
                }

                self.eval_func(callee, eval_args).map(EvalFlow::Val)
            }

            WireExpr::FieldAccess(target_expr, field_name) => {
                let target = eval_val!(self, target_expr, frame);
                self.eval_field_access_target(target, field_name)
                    .map(EvalFlow::Val)
            }

            WireExpr::Dup(idx) => {
                let val = frame.get(*idx)?.clone();
                match val {
                    RuntimeValue::HeapPtr(addr) => {
                        if !addr.is_null() {
                            self.heap.try_dup(addr)?;
                        }
                    }
                    RuntimeValue::VecHandle(h) => {
                        self.heap.try_dup_vec(h)?;
                    }
                    RuntimeValue::StrHandle(h) => {
                        self.heap.try_dup_str(h)?;
                    }
                    _ => {}
                }
                Ok(EvalFlow::Val(RuntimeValue::Unit))
            }

            WireExpr::Drop(idx) => {
                let val = frame.get(*idx)?.clone();
                match val {
                    RuntimeValue::HeapPtr(addr) => {
                        if !addr.is_null() {
                            self.heap.try_drop(addr)?;
                        }
                    }
                    RuntimeValue::VecHandle(h) => {
                        self.heap.try_drop_vec(h)?;
                    }
                    RuntimeValue::StrHandle(h) => {
                        self.heap.try_drop_str(h)?;
                    }
                    _ => {}
                }
                Ok(EvalFlow::Val(RuntimeValue::Unit))
            }

            WireExpr::DropReuse(idx) => {
                let val = frame.get(*idx)?;
                let tok = match val {
                    RuntimeValue::HeapPtr(addr) if !addr.is_null() => {
                        self.heap.try_drop_reuse(*addr)?
                    }
                    _ => None,
                };
                Ok(EvalFlow::Val(RuntimeValue::ReuseTok(tok)))
            }

            WireExpr::Reuse(token_idx, ctor, args) => {
                let tok_val = frame.get(*token_idx)?;
                let opt_tok = match tok_val {
                    RuntimeValue::ReuseTok(t) => *t,
                    RuntimeValue::HeapPtr(addr) => {
                        if self.heap.is_reserved(*addr) {
                            Some(ReuseToken(*addr))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };

                let mut field_vals = Vec::with_capacity(args.len());
                for a in args {
                    field_vals.push(eval_val!(self, a, frame));
                }

                let addr = self.heap.try_reuse(opt_tok, ctor, field_vals)?;
                Ok(EvalFlow::Val(RuntimeValue::HeapPtr(addr)))
            }

            WireExpr::RegionScope(region_name, body) => {
                let next_idx = self.regions.len() as u32;
                let region = self
                    .regions
                    .entry(region_name.clone())
                    .or_insert_with(|| {
                        LinearRegion::with_generation(
                            LinearRegion::DEFAULT_CAPACITY,
                            next_idx.saturating_mul(1 << 20),
                        )
                    });
                let mark = region.mark();

                let res = self.eval_expr_flow(body, frame);

                if let Some(r) = self.regions.get_mut(region_name) {
                    if let Err(err) = r.rollback(mark) {
                        if res.is_ok() {
                            return Err(EvalError::Custom(format!(
                                "Region '{region_name}' rollback failed: {err}"
                            )));
                        }
                    }
                }
                res
            }

            WireExpr::RegionAlloc(region_name, ctor, args) => {
                let mut field_vals = Vec::with_capacity(args.len());
                for a in args {
                    field_vals.push(eval_val!(self, a, frame));
                }

                let region = self
                    .regions
                    .get_mut(region_name)
                    .ok_or_else(|| EvalError::UndefinedRegion(region_name.clone()))?;

                let slice = region
                    .alloc_ctor(ctor.clone(), field_vals)
                    .map_err(|_| EvalError::RegionOom {
                        region: region_name.clone(),
                    })?;

                Ok(EvalFlow::Val(RuntimeValue::ArenaPtr(slice)))
            }

            WireExpr::Add(lhs, rhs) => {
                let l = eval_val!(self, lhs, frame);
                let r = eval_val!(self, rhs, frame);
                match (l, r) {
                    (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::I64(a.wrapping_add(b))))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::U64(a.wrapping_add(b))))
                    }
                    (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::I64(a.wrapping_add(b as i64))))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::U64(a.wrapping_add(b as u64))))
                    }
                    (RuntimeValue::F64(a), RuntimeValue::F64(b)) => Ok(EvalFlow::Val(
                        RuntimeValue::F64((f64::from_bits(a) + f64::from_bits(b)).to_bits()),
                    )),
                    (l, r) => Err(EvalError::TypeMismatch {
                        expected: "matching numbers".into(),
                        found: format!("{} and {}", l.type_name(), r.type_name()),
                    }),
                }
            }

            WireExpr::Sub(lhs, rhs) => {
                let l = eval_val!(self, lhs, frame);
                let r = eval_val!(self, rhs, frame);
                match (l, r) {
                    (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::I64(a.wrapping_sub(b))))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::U64(a.wrapping_sub(b))))
                    }
                    (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::I64(a.wrapping_sub(b as i64))))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::U64(a.wrapping_sub(b as u64))))
                    }
                    (RuntimeValue::F64(a), RuntimeValue::F64(b)) => Ok(EvalFlow::Val(
                        RuntimeValue::F64((f64::from_bits(a) - f64::from_bits(b)).to_bits()),
                    )),
                    (l, r) => Err(EvalError::TypeMismatch {
                        expected: "matching numbers".into(),
                        found: format!("{} and {}", l.type_name(), r.type_name()),
                    }),
                }
            }

            WireExpr::Mul(lhs, rhs) => {
                let l = eval_val!(self, lhs, frame);
                let r = eval_val!(self, rhs, frame);
                match (l, r) {
                    (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::I64(a.wrapping_mul(b))))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::U64(a.wrapping_mul(b))))
                    }
                    (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::I64(a.wrapping_mul(b as i64))))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::U64(a.wrapping_mul(b as u64))))
                    }
                    (RuntimeValue::F64(a), RuntimeValue::F64(b)) => Ok(EvalFlow::Val(
                        RuntimeValue::F64((f64::from_bits(a) * f64::from_bits(b)).to_bits()),
                    )),
                    (l, r) => Err(EvalError::TypeMismatch {
                        expected: "matching numbers".into(),
                        found: format!("{} and {}", l.type_name(), r.type_name()),
                    }),
                }
            }

            WireExpr::Le(lhs, rhs) => {
                let l = eval_val!(self, lhs, frame);
                let r = eval_val!(self, rhs, frame);
                match (l, r) {
                    (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::Bool(a <= b)))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::Bool(a <= b)))
                    }
                    (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::Bool(a <= b as i64)))
                    }
                    (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                        Ok(EvalFlow::Val(RuntimeValue::Bool((a as i64) <= b)))
                    }
                    (RuntimeValue::F64(a), RuntimeValue::F64(b)) => Ok(EvalFlow::Val(
                        RuntimeValue::Bool(f64::from_bits(a) <= f64::from_bits(b)),
                    )),
                    (l, r) => Err(EvalError::TypeMismatch {
                        expected: "matching numbers".into(),
                        found: format!("{} and {}", l.type_name(), r.type_name()),
                    }),
                }
            }

            WireExpr::Eq(lhs, rhs) => {
                let l = eval_val!(self, lhs, frame);
                let r = eval_val!(self, rhs, frame);
                Ok(EvalFlow::Val(RuntimeValue::Bool(Self::runtime_values_eq(
                    &l, &r,
                ))))
            }

            WireExpr::Binary(op, lhs, rhs) => {
                if op == "&&" {
                    let l = eval_val!(self, lhs, frame);
                    let a = l.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                        expected: "bool".into(),
                        found: l.type_name().into(),
                    })?;
                    if !a {
                        return Ok(EvalFlow::Val(RuntimeValue::Bool(false)));
                    }
                    let r = eval_val!(self, rhs, frame);
                    let b = r.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                        expected: "bool".into(),
                        found: r.type_name().into(),
                    })?;
                    return Ok(EvalFlow::Val(RuntimeValue::Bool(b)));
                }
                if op == "||" {
                    let l = eval_val!(self, lhs, frame);
                    let a = l.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                        expected: "bool".into(),
                        found: l.type_name().into(),
                    })?;
                    if a {
                        return Ok(EvalFlow::Val(RuntimeValue::Bool(true)));
                    }
                    let r = eval_val!(self, rhs, frame);
                    let b = r.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                        expected: "bool".into(),
                        found: r.type_name().into(),
                    })?;
                    return Ok(EvalFlow::Val(RuntimeValue::Bool(b)));
                }
                let l = eval_val!(self, lhs, frame);
                let r = eval_val!(self, rhs, frame);
                Self::eval_binary_op(op, l, r).map(EvalFlow::Val)
            }

            WireExpr::Unary(op, inner) => {
                let val = eval_val!(self, inner, frame);
                Self::eval_unary_op(op, val).map(EvalFlow::Val)
            }

            WireExpr::DialectOp {
                dialect, op, args, ..
            } => self.eval_dialect_op_flow(dialect, op, args, frame),
        }
    }

    /// Flexible equality comparison handling pointers vs integer sentinels (e.g. HeapPtr == 0).
    pub fn runtime_values_eq(l: &RuntimeValue, r: &RuntimeValue) -> bool {
        match (l, r) {
            (RuntimeValue::HeapPtr(a), RuntimeValue::U64(n)) => (a.0 as u64) == *n,
            (RuntimeValue::U64(n), RuntimeValue::HeapPtr(a)) => *n == (a.0 as u64),
            (RuntimeValue::HeapPtr(a), RuntimeValue::I64(n)) => (a.0 as i64) == *n,
            (RuntimeValue::I64(n), RuntimeValue::HeapPtr(a)) => *n == (a.0 as i64),
            (RuntimeValue::HeapPtr(a), RuntimeValue::HeapPtr(b)) => a == b,
            (RuntimeValue::I64(a), RuntimeValue::U64(b)) => *a >= 0 && (*a as u64) == *b,
            (RuntimeValue::U64(a), RuntimeValue::I64(b)) => *b >= 0 && *a == (*b as u64),
            _ => l == r,
        }
    }

    #[inline(never)]
    fn eval_binary_op(
        op: &str,
        l: RuntimeValue,
        r: RuntimeValue,
    ) -> Result<RuntimeValue, EvalError> {
        match op {
            "+" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_add(b)))
                }
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_add(b)))
                }
                (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_add(b as i64)))
                }
                (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_add(b as u64)))
                }
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::F64((f64::from_bits(a) + f64::from_bits(b)).to_bits()))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "-" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_sub(b)))
                }
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_sub(b)))
                }
                (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_sub(b as i64)))
                }
                (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_sub(b as u64)))
                }
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::F64((f64::from_bits(a) - f64::from_bits(b)).to_bits()))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "*" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_mul(b)))
                }
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_mul(b)))
                }
                (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_mul(b as i64)))
                }
                (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_mul(b as u64)))
                }
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::F64((f64::from_bits(a) * f64::from_bits(b)).to_bits()))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "/" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                    if b == 0 {
                        return Err(EvalError::DivisionByZero);
                    }
                    Ok(RuntimeValue::I64(a.wrapping_div(b)))
                }
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                    if b == 0 {
                        return Err(EvalError::DivisionByZero);
                    }
                    Ok(RuntimeValue::U64(a / b))
                }
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::F64((f64::from_bits(a) / f64::from_bits(b)).to_bits()))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "%" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                    if b == 0 {
                        return Err(EvalError::DivisionByZero);
                    }
                    Ok(RuntimeValue::I64(a.wrapping_rem(b)))
                }
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                    if b == 0 {
                        return Err(EvalError::DivisionByZero);
                    }
                    Ok(RuntimeValue::U64(a % b))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching integers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "<" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => Ok(RuntimeValue::Bool(a < b)),
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => Ok(RuntimeValue::Bool(a < b)),
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::Bool(f64::from_bits(a) < f64::from_bits(b)))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "<=" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => Ok(RuntimeValue::Bool(a <= b)),
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => Ok(RuntimeValue::Bool(a <= b)),
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::Bool(f64::from_bits(a) <= f64::from_bits(b)))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            ">" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => Ok(RuntimeValue::Bool(a > b)),
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => Ok(RuntimeValue::Bool(a > b)),
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::Bool(f64::from_bits(a) > f64::from_bits(b)))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            ">=" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => Ok(RuntimeValue::Bool(a >= b)),
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => Ok(RuntimeValue::Bool(a >= b)),
                (RuntimeValue::F64(a), RuntimeValue::F64(b)) => {
                    Ok(RuntimeValue::Bool(f64::from_bits(a) >= f64::from_bits(b)))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching numbers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "==" => Ok(RuntimeValue::Bool(Self::runtime_values_eq(&l, &r))),
            "!=" => Ok(RuntimeValue::Bool(!Self::runtime_values_eq(&l, &r))),
            "&" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => Ok(RuntimeValue::I64(a & b)),
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => Ok(RuntimeValue::U64(a & b)),
                (RuntimeValue::Bool(a), RuntimeValue::Bool(b)) => Ok(RuntimeValue::Bool(a & b)),
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching integers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "|" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => Ok(RuntimeValue::I64(a | b)),
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => Ok(RuntimeValue::U64(a | b)),
                (RuntimeValue::Bool(a), RuntimeValue::Bool(b)) => Ok(RuntimeValue::Bool(a | b)),
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching integers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "^" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => Ok(RuntimeValue::I64(a ^ b)),
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => Ok(RuntimeValue::U64(a ^ b)),
                (RuntimeValue::Bool(a), RuntimeValue::Bool(b)) => Ok(RuntimeValue::Bool(a ^ b)),
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "matching integers".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "<<" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_shl(b as u32)))
                }
                (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_shl(b as u32)))
                }
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_shl(b as u32)))
                }
                (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_shl(b as u32)))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "integer".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            ">>" => match (l, r) {
                (RuntimeValue::I64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_shr(b as u32)))
                }
                (RuntimeValue::I64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::I64(a.wrapping_shr(b as u32)))
                }
                (RuntimeValue::U64(a), RuntimeValue::U64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_shr(b as u32)))
                }
                (RuntimeValue::U64(a), RuntimeValue::I64(b)) => {
                    Ok(RuntimeValue::U64(a.wrapping_shr(b as u32)))
                }
                (l, r) => Err(EvalError::TypeMismatch {
                    expected: "integer".into(),
                    found: format!("{} and {}", l.type_name(), r.type_name()),
                }),
            },
            "&&" => {
                let a = l.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                    expected: "bool".into(),
                    found: l.type_name().into(),
                })?;
                let b = r.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                    expected: "bool".into(),
                    found: r.type_name().into(),
                })?;
                Ok(RuntimeValue::Bool(a && b))
            }
            "||" => {
                let a = l.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                    expected: "bool".into(),
                    found: l.type_name().into(),
                })?;
                let b = r.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                    expected: "bool".into(),
                    found: r.type_name().into(),
                })?;
                Ok(RuntimeValue::Bool(a || b))
            }
            _ => Err(EvalError::Custom(format!(
                "Unsupported binary operator: '{op}'"
            ))),
        }
    }

    #[inline(never)]
    fn eval_unary_op(op: &str, val: RuntimeValue) -> Result<RuntimeValue, EvalError> {
        match op {
            "-" => match val {
                RuntimeValue::I64(a) => Ok(RuntimeValue::I64(a.wrapping_neg())),
                RuntimeValue::U64(a) => Ok(RuntimeValue::U64(a.wrapping_neg())),
                RuntimeValue::F64(bits) => {
                    Ok(RuntimeValue::F64((-f64::from_bits(bits)).to_bits()))
                }
                other => Err(EvalError::TypeMismatch {
                    expected: "number".into(),
                    found: other.type_name().into(),
                }),
            },
            "!" => {
                let b = val.as_bool().ok_or_else(|| EvalError::TypeMismatch {
                    expected: "bool".into(),
                    found: val.type_name().into(),
                })?;
                Ok(RuntimeValue::Bool(!b))
            }
            "~" => match val {
                RuntimeValue::I64(a) => Ok(RuntimeValue::I64(!a)),
                RuntimeValue::U64(a) => Ok(RuntimeValue::U64(!a)),
                other => Err(EvalError::TypeMismatch {
                    expected: "integer".into(),
                    found: other.type_name().into(),
                }),
            },
            _ => Err(EvalError::Custom(format!(
                "Unsupported unary operator: '{op}'"
            ))),
        }
    }

    #[inline(never)]
    fn eval_field_access_target(
        &self,
        target: RuntimeValue,
        field_name: &str,
    ) -> Result<RuntimeValue, EvalError> {
        match target {
            RuntimeValue::HeapPtr(addr) => {
                let slot = self
                    .heap
                    .get_cell(addr)
                    .ok_or(EvalError::InvalidHeapAddr(addr))?;
                let (ctor, fields) = match slot {
                    CellSlot::Occupied { ctor, fields, .. } => (ctor.clone(), fields.clone()),
                    _ => return Err(EvalError::FreedCellAccess(addr)),
                };
                if let Some(type_meta) = self.type_defs.get(&ctor) {
                    if let Some(idx) = type_meta.iter().position(|(f, _)| f == field_name) {
                        return Ok(fields[idx].clone());
                    }
                }
                // Canonical `Option<T>` / `Result<T, E>` enum layout fallback for builtin return values
                // (`vec_pop`, `str_from_utf8`, `str_find`, `str_parse_u64`, WASI intrinsics).
                if (ctor == "Option" || ctor.starts_with("Option__inst__")) && fields.len() >= 3 {
                    if field_name == "__axiom_enum_tag" {
                        return Ok(fields[0].clone());
                    }
                    if field_name.starts_with("__variant__0__") {
                        return Ok(fields[1].clone());
                    }
                    if field_name.starts_with("__variant__1__") || field_name == "val" {
                        return Ok(fields[2].clone());
                    }
                }
                if (ctor == "Result" || ctor.starts_with("Result__inst__")) && fields.len() >= 3 {
                    if field_name == "__axiom_enum_tag" {
                        return Ok(fields[0].clone());
                    }
                    if field_name.starts_with("__variant__0__") || field_name == "val" {
                        return Ok(fields[1].clone());
                    }
                    if field_name.starts_with("__variant__1__") || field_name == "err" {
                        return Ok(fields[2].clone());
                    }
                }
                if self.type_defs.contains_key(&ctor) {
                    Err(EvalError::UndefinedField {
                        type_name: ctor,
                        field: field_name.to_string(),
                    })
                } else {
                    Err(EvalError::UndefinedType(ctor))
                }
            }
            RuntimeValue::ArenaPtr(slice) => {
                let mut stale_candidate: Option<(String, String)> = None;
                let mut found: Option<(String, Vec<RuntimeValue>)> = None;

                for (reg_name, reg) in &self.regions {
                    match reg.read_ctor(&slice) {
                        Ok(Some((ctor, fields))) => {
                            found = Some((ctor.to_string(), fields.to_vec()));
                            break;
                        }
                        Ok(None) => {}
                        Err(err) => {
                            let reg_bracket = reg.generation() >> 20;
                            let slice_bracket = slice.generation() >> 20;
                            if reg_bracket == slice_bracket || stale_candidate.is_none() {
                                stale_candidate = Some((reg_name.clone(), err.to_string()));
                            }
                        }
                    }
                }

                if let Some((ctor, fields)) = found {
                    let type_meta = self
                        .type_defs
                        .get(&ctor)
                        .ok_or_else(|| EvalError::UndefinedType(ctor.clone()))?;
                    let idx = type_meta
                        .iter()
                        .position(|(f, _)| f == field_name)
                        .ok_or_else(|| EvalError::UndefinedField {
                            type_name: ctor.clone(),
                            field: field_name.to_string(),
                        })?;
                    if idx >= fields.len() {
                        return Err(EvalError::Custom(format!(
                            "Field index {idx} out of bounds for region record '{ctor}'"
                        )));
                    }
                    return Ok(fields[idx].clone());
                }

                if let Some((region, details)) = stale_candidate {
                    return Err(EvalError::StaleHandle { region, details });
                }

                Err(EvalError::InvalidFieldAccess {
                    type_found: "ArenaPtr".into(),
                    field: field_name.to_string(),
                })
            }
            RuntimeValue::Ctor { name, fields } => {
                let type_meta = self
                    .type_defs
                    .get(&name)
                    .ok_or_else(|| EvalError::UndefinedType(name.clone()))?;
                let idx = type_meta
                    .iter()
                    .position(|(f, _)| f == field_name)
                    .ok_or_else(|| EvalError::UndefinedField {
                        type_name: name.clone(),
                        field: field_name.to_string(),
                    })?;
                Ok(fields[idx].clone())
            }
            other => Err(EvalError::InvalidFieldAccess {
                type_found: other.type_name().into(),
                field: field_name.to_string(),
            }),
        }
    }

    #[inline(never)]
    fn eval_dialect_op_flow(
        &mut self,
        dialect: &str,
        op: &str,
        args: &[WireExpr],
        frame: &mut Frame,
    ) -> Result<EvalFlow, EvalError> {
        if dialect == "core" {
            if let Some(ctor) = op.strip_prefix("ctor_") {
                let mut field_vals = Vec::with_capacity(args.len());
                for a in args {
                    field_vals.push(eval_val!(self, a, frame));
                }
                let addr = self.heap.alloc_ctor(ctor.to_string(), field_vals);
                return Ok(EvalFlow::Val(RuntimeValue::HeapPtr(addr)));
            }

            if op == "is_unique" && !args.is_empty() {
                let val = eval_val!(self, &args[0], frame);
                let unique = match val {
                    RuntimeValue::HeapPtr(addr) => self.heap.is_unique(addr),
                    RuntimeValue::VecHandle(h) => self.heap.vec_rc(h).unwrap_or(0) == 1,
                    RuntimeValue::StrHandle(h) => self.heap.str_rc(h).unwrap_or(0) == 1,
                    _ => false,
                };
                return Ok(EvalFlow::Val(RuntimeValue::Bool(unique)));
            }

            if op == "tuple" {
                let mut items = Vec::with_capacity(args.len());
                for a in args {
                    items.push(eval_val!(self, a, frame));
                }
                return Ok(EvalFlow::Val(RuntimeValue::Tuple(items)));
            }

            if op == "theta" && args.len() >= 2 {
                let n = args.len();
                let init_exprs = &args[..n - 2];
                let cond_expr = &args[n - 2];
                let step_expr = &args[n - 1];

                let mut current_state = Vec::with_capacity(init_exprs.len());
                for init in init_exprs {
                    current_state.push(eval_val!(self, init, frame));
                }

                let base_depth = frame.depth();
                let mut iterations = 0;
                loop {
                    if iterations >= self.max_loop_iterations {
                        return Err(EvalError::LoopLimitExceeded {
                            limit: self.max_loop_iterations,
                        });
                    }
                    iterations += 1;

                    // SWM-031: Preserve outer lexical bindings underneath theta loop state binders
                    for v in &current_state {
                        frame.push(v.clone());
                    }

                    let cond_flow = self.eval_expr_flow(cond_expr, frame);
                    let cond = match cond_flow {
                        Ok(EvalFlow::Val(v)) => v,
                        Ok(ret @ EvalFlow::Return(_)) => {
                            frame.bindings.truncate(base_depth);
                            return Ok(ret);
                        }
                        Err(e) => {
                            frame.bindings.truncate(base_depth);
                            return Err(e);
                        }
                    };

                    let cond_bool = match cond {
                        RuntimeValue::Bool(b) => b,
                        RuntimeValue::I64(n) => n != 0,
                        RuntimeValue::U64(n) => n != 0,
                        _ => false,
                    };
                    if !cond_bool {
                        frame.bindings.truncate(base_depth);
                        break;
                    }

                    let step_flow = self.eval_expr_flow(step_expr, frame);
                    frame.bindings.truncate(base_depth);
                    let next_state = match step_flow? {
                        EvalFlow::Val(v) => v,
                        ret @ EvalFlow::Return(_) => return Ok(ret),
                    };
                    match next_state {
                        RuntimeValue::Tuple(items) => current_state = items,
                        single => {
                            if current_state.len() <= 1 {
                                current_state = vec![single];
                            } else if let Some(last_slot) = current_state.last_mut() {
                                *last_slot = single;
                            }
                        }
                    }
                }

                return Ok(EvalFlow::Val(
                    current_state.pop().unwrap_or(RuntimeValue::Unit),
                ));
            }
        }

        Ok(EvalFlow::Val(RuntimeValue::Unit))
    }

    fn as_f64_arg(v: &RuntimeValue) -> Result<f64, EvalError> {
        match v {
            RuntimeValue::F64(bits) => Ok(f64::from_bits(*bits)),
            RuntimeValue::I64(n) => Ok(*n as f64),
            RuntimeValue::U64(n) => Ok(*n as f64),
            other => Err(EvalError::TypeMismatch {
                expected: "f64".into(),
                found: other.type_name().into(),
            }),
        }
    }

    fn as_f32_arg(v: &RuntimeValue) -> Result<f32, EvalError> {
        match v {
            RuntimeValue::F64(bits) => Ok(f64::from_bits(*bits) as f32),
            RuntimeValue::I64(n) => Ok(*n as f32),
            RuntimeValue::U64(n) => Ok(*n as f32),
            other => Err(EvalError::TypeMismatch {
                expected: "f32".into(),
                found: other.type_name().into(),
            }),
        }
    }

    fn as_u64_bits_arg(v: &RuntimeValue) -> Result<u64, EvalError> {
        match v {
            RuntimeValue::U64(n) => Ok(*n),
            RuntimeValue::I64(n) => Ok(*n as u64),
            other => Err(EvalError::TypeMismatch {
                expected: "u64".into(),
                found: other.type_name().into(),
            }),
        }
    }

    fn as_i64_bits_arg(v: &RuntimeValue) -> Result<i64, EvalError> {
        match v {
            RuntimeValue::I64(n) => Ok(*n),
            RuntimeValue::U64(n) => Ok(*n as i64),
            other => Err(EvalError::TypeMismatch {
                expected: "i64".into(),
                found: other.type_name().into(),
            }),
        }
    }

    #[inline]
    fn f32_to_rv(v: f32) -> RuntimeValue {
        RuntimeValue::F64((v as f64).to_bits())
    }

    #[inline]
    fn f64_to_rv(v: f64) -> RuntimeValue {
        RuntimeValue::F64(v.to_bits())
    }

    fn check_arity(func: &str, expected: usize, args: &[RuntimeValue]) -> Result<(), EvalError> {
        if args.len() != expected {
            Err(EvalError::ArityMismatch {
                func: func.to_string(),
                expected,
                found: args.len(),
            })
        } else {
            Ok(())
        }
    }

    fn as_vec_handle_arg(v: &RuntimeValue) -> Result<VecHandle, EvalError> {
        match v {
            RuntimeValue::VecHandle(h) => Ok(*h),
            other => Err(EvalError::TypeMismatch {
                expected: "VecHandle".into(),
                found: other.type_name().into(),
            }),
        }
    }

    fn read_str_arg(&self, v: &RuntimeValue) -> Result<String, EvalError> {
        match v {
            RuntimeValue::StrHandle(h) => Ok(self.heap.try_str_as_str(*h)?.to_string()),
            RuntimeValue::String(s) => Ok(s.clone()),
            other => Err(EvalError::TypeMismatch {
                expected: "Str".into(),
                found: other.type_name().into(),
            }),
        }
    }

    fn verify_cap_arg(
        intrinsic: &str,
        required: &str,
        arg: &RuntimeValue,
    ) -> Result<(), EvalError> {
        match arg {
            RuntimeValue::CapToken(found) if found == required => Ok(()),
            RuntimeValue::CapToken(found) => Err(EvalError::CapabilityDenied {
                intrinsic: intrinsic.to_string(),
                required: required.to_string(),
                found: found.clone(),
            }),
            other => Err(EvalError::CapabilityDenied {
                intrinsic: intrinsic.to_string(),
                required: required.to_string(),
                found: other.type_name().to_string(),
            }),
        }
    }

    fn alloc_option_value(&mut self, value: Option<RuntimeValue>) -> RuntimeValue {
        let fields = match value {
            None => vec![
                RuntimeValue::U64(0),
                RuntimeValue::U64(0),
                RuntimeValue::U64(0),
            ],
            Some(v) => vec![RuntimeValue::U64(1), RuntimeValue::U64(0), v],
        };
        let addr = self.heap.alloc_ctor("Option", fields);
        RuntimeValue::HeapPtr(addr)
    }

    fn alloc_result_value(
        &mut self,
        result: Result<RuntimeValue, RuntimeValue>,
    ) -> RuntimeValue {
        let fields = match result {
            Ok(v) => vec![RuntimeValue::U64(0), v, RuntimeValue::U64(0)],
            Err(e) => vec![RuntimeValue::U64(1), RuntimeValue::U64(0), e],
        };
        let addr = self.heap.alloc_ctor("Result", fields);
        RuntimeValue::HeapPtr(addr)
    }

    #[inline(never)]
    fn try_eval_builtin_intrinsic(
        &mut self,
        callee: &str,
        args: &[RuntimeValue],
    ) -> Result<Option<RuntimeValue>, EvalError> {
        let (base_callee, explicit_targs) = split_generic_header(callee);
        let res = match base_callee {
            // Exact f64 math
            "abs_f64" => {
                Self::check_arity(callee, 1, args)?;
                Self::f64_to_rv(Self::as_f64_arg(&args[0])?.abs())
            }
            "min_f64" => {
                Self::check_arity(callee, 2, args)?;
                Self::f64_to_rv(Self::as_f64_arg(&args[0])?.min(Self::as_f64_arg(&args[1])?))
            }
            "max_f64" => {
                Self::check_arity(callee, 2, args)?;
                Self::f64_to_rv(Self::as_f64_arg(&args[0])?.max(Self::as_f64_arg(&args[1])?))
            }
            "floor_f64" => {
                Self::check_arity(callee, 1, args)?;
                Self::f64_to_rv(Self::as_f64_arg(&args[0])?.floor())
            }
            "sqrt_f64" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f64_arg(&args[0])?;
                Self::f64_to_rv(if x > 0.0_f64 { x.sqrt() } else { 0.0_f64 })
            }
            "rsqrt_f64" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f64_arg(&args[0])?;
                let eps = f64::from_bits(0x01A56E1FC2F8F359);
                let safe = if x > eps { x } else { eps };
                Self::f64_to_rv(1.0_f64 / safe.sqrt())
            }
            "fma_f64" => {
                Self::check_arity(callee, 3, args)?;
                let a = Self::as_f64_arg(&args[0])?;
                let b = Self::as_f64_arg(&args[1])?;
                let c = Self::as_f64_arg(&args[2])?;
                Self::f64_to_rv(a.mul_add(b, c))
            }
            "sin_f64" => {
                Self::check_arity(callee, 1, args)?;
                Self::f64_to_rv(deterministic_sin_f64(Self::as_f64_arg(&args[0])?))
            }
            "cos_f64" => {
                Self::check_arity(callee, 1, args)?;
                Self::f64_to_rv(deterministic_cos_f64(Self::as_f64_arg(&args[0])?))
            }
            "exp_f64" => {
                Self::check_arity(callee, 1, args)?;
                Self::f64_to_rv(deterministic_exp_f64(Self::as_f64_arg(&args[0])?))
            }

            // Fast shader f32 math
            "abs_f32" => {
                Self::check_arity(callee, 1, args)?;
                Self::f32_to_rv(Self::as_f32_arg(&args[0])?.abs())
            }
            "min_f32" => {
                Self::check_arity(callee, 2, args)?;
                Self::f32_to_rv(Self::as_f32_arg(&args[0])?.min(Self::as_f32_arg(&args[1])?))
            }
            "max_f32" => {
                Self::check_arity(callee, 2, args)?;
                Self::f32_to_rv(Self::as_f32_arg(&args[0])?.max(Self::as_f32_arg(&args[1])?))
            }
            "floor_f32" => {
                Self::check_arity(callee, 1, args)?;
                Self::f32_to_rv(Self::as_f32_arg(&args[0])?.floor())
            }
            "sqrt_f32" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f32_arg(&args[0])?;
                Self::f32_to_rv(if x > 0.0_f32 { x.sqrt() } else { 0.0_f32 })
            }
            "rsqrt_f32" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f32_arg(&args[0])?;
                let eps = f32::from_bits(0x03C9F2CA);
                let safe = if x > eps { x } else { eps };
                Self::f32_to_rv(1.0_f32 / safe.sqrt())
            }
            "fma_f32" => {
                Self::check_arity(callee, 3, args)?;
                let a = Self::as_f32_arg(&args[0])?;
                let b = Self::as_f32_arg(&args[1])?;
                let c = Self::as_f32_arg(&args[2])?;
                Self::f32_to_rv(((a as f64) * (b as f64) + (c as f64)) as f32)
            }
            "sin_f32" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f32_arg(&args[0])?;
                Self::f32_to_rv(deterministic_sin_f64(x as f64) as f32)
            }
            "cos_f32" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f32_arg(&args[0])?;
                Self::f32_to_rv(deterministic_cos_f64(x as f64) as f32)
            }
            "exp_f32" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f32_arg(&args[0])?;
                let xc = if x.is_nan() {
                    0.0_f32
                } else {
                    x.clamp(-87.0_f32, 88.0_f32)
                };
                Self::f32_to_rv(deterministic_exp_f64(xc as f64) as f32)
            }

            // Type casts & pixel packer
            "f64_to_f32" => {
                Self::check_arity(callee, 1, args)?;
                Self::f32_to_rv(Self::as_f64_arg(&args[0])? as f32)
            }
            "f32_to_f64" => {
                Self::check_arity(callee, 1, args)?;
                Self::f64_to_rv(Self::as_f32_arg(&args[0])? as f64)
            }
            "i64_to_f64" => {
                Self::check_arity(callee, 1, args)?;
                Self::f64_to_rv(Self::as_i64_bits_arg(&args[0])? as f64)
            }
            "u32_to_f32" => {
                Self::check_arity(callee, 1, args)?;
                let u = Self::as_u64_bits_arg(&args[0])? as u32;
                Self::f32_to_rv(u as f32)
            }
            "u64_to_f32" => {
                Self::check_arity(callee, 1, args)?;
                let u = Self::as_u64_bits_arg(&args[0])?;
                Self::f32_to_rv(u as f32)
            }
            "f32_to_u32_sat" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f32_arg(&args[0])?;
                RuntimeValue::U64((x as u32) as u64)
            }
            "f32_to_u64_sat" => {
                Self::check_arity(callee, 1, args)?;
                let x = Self::as_f32_arg(&args[0])?;
                RuntimeValue::U64(x as u64)
            }
            "pack_bgra8_f32" => {
                Self::check_arity(callee, 4, args)?;
                let r = Self::as_f32_arg(&args[0])?;
                let g = Self::as_f32_arg(&args[1])?;
                let b = Self::as_f32_arg(&args[2])?;
                let a = Self::as_f32_arg(&args[3])?;
                RuntimeValue::U64(pack_bgra8_f32_scalar(r, g, b, a) as u64)
            }

            // Linear memory & read-only slice intrinsics
            "mem_load_u64" => {
                Self::check_arity(callee, 1, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])? as usize;
                RuntimeValue::U64(self.read_mem_u64(idx))
            }
            "mem_store_u64" => {
                Self::check_arity(callee, 2, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])? as usize;
                let val = Self::as_u64_bits_arg(&args[1])?;
                self.write_mem_u64(idx, val);
                RuntimeValue::U64(val)
            }
            "mem_load_u8" | "wasm_mem_load_u8" => {
                Self::check_arity(callee, 1, args)?;
                let addr = (Self::as_u64_bits_arg(&args[0])? as usize) & 524_287;
                let word = self.read_mem_u64(addr >> 3);
                let shift = ((addr & 7) as u32) * 8;
                RuntimeValue::U64((word >> shift) & 0xFF)
            }
            "mem_store_u8" | "wasm_mem_store_u8" => {
                Self::check_arity(callee, 2, args)?;
                let addr = (Self::as_u64_bits_arg(&args[0])? as usize) & 524_287;
                let b = Self::as_u64_bits_arg(&args[1])? & 0xFF;
                let word_idx = addr >> 3;
                let shift = ((addr & 7) as u32) * 8;
                let old = self.read_mem_u64(word_idx);
                let mask = !(0xFFu64 << shift);
                self.write_mem_u64(word_idx, (old & mask) | (b << shift));
                RuntimeValue::U64(b)
            }
            "mem_load_f64" => {
                Self::check_arity(callee, 1, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])? as usize;
                RuntimeValue::F64(self.read_mem_u64(idx))
            }
            "mem_store_f64" => {
                Self::check_arity(callee, 2, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])? as usize;
                let val = Self::as_f64_arg(&args[1])?;
                self.write_mem_u64(idx, val.to_bits());
                Self::f64_to_rv(val)
            }
            "mem_load_f32" => {
                Self::check_arity(callee, 1, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])? as usize;
                let bits = self.read_mem_u64(idx) as u32;
                Self::f32_to_rv(f32::from_bits(bits))
            }
            "mem_store_f32" => {
                Self::check_arity(callee, 2, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])? as usize;
                let val = Self::as_f32_arg(&args[1])?;
                self.write_mem_u64(idx, val.to_bits() as u64);
                Self::f32_to_rv(val)
            }
            "slice_load_f32" => {
                Self::check_arity(callee, 2, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])?;
                let len = Self::as_u64_bits_arg(&args[1])?;
                if idx < len {
                    let bits = self.read_mem_u64(idx as usize) as u32;
                    Self::f32_to_rv(f32::from_bits(bits))
                } else {
                    Self::f32_to_rv(0.0_f32)
                }
            }
            "slice_load_f64" => {
                Self::check_arity(callee, 2, args)?;
                let idx = Self::as_u64_bits_arg(&args[0])?;
                let len = Self::as_u64_bits_arg(&args[1])?;
                if idx < len {
                    RuntimeValue::F64(self.read_mem_u64(idx as usize))
                } else {
                    Self::f64_to_rv(0.0_f64)
                }
            }

            // SliceView-backed read-only slice intrinsics (`vec_as_slice` interoperability)
            "slice_len" => {
                Self::check_arity(callee, 1, args)?;
                match &args[0] {
                    RuntimeValue::SliceView(elems) => RuntimeValue::U64(elems.len() as u64),
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "SliceView".into(),
                            found: other.type_name().into(),
                        })
                    }
                }
            }
            "slice_get_u64" | "slice_get_u8" | "slice_get_i64" | "slice_get_f64"
            | "slice_get_f32" => {
                Self::check_arity(callee, 2, args)?;
                let idx = Self::as_u64_bits_arg(&args[1])? as usize;
                match &args[0] {
                    RuntimeValue::SliceView(elems) => {
                        elems.get(idx).cloned().ok_or_else(|| EvalError::IndexOutOfBounds {
                            kind: "Slice".into(),
                            index: idx,
                            len: elems.len(),
                        })?
                    }
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "SliceView".into(),
                            found: other.type_name().into(),
                        })
                    }
                }
            }

            // =================================================================
            // AXIOM v7.0: 10 Owned `Vec<T>` Intrinsics
            // =================================================================
            "vec_new" => {
                Self::check_arity(callee, 1, args)?;
                let cap = Self::as_u64_bits_arg(&args[0])? as usize;
                let elem_ty = explicit_targs
                    .first()
                    .cloned()
                    .unwrap_or_else(|| "u64".to_string());
                let handle = self.heap.alloc_vec(elem_ty, cap)?;
                RuntimeValue::VecHandle(handle)
            }
            "vec_len" => {
                Self::check_arity(callee, 1, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                RuntimeValue::U64(self.heap.vec_len(h)? as u64)
            }
            "vec_cap" => {
                Self::check_arity(callee, 1, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                RuntimeValue::U64(self.heap.vec_cap(h)? as u64)
            }
            "vec_push" => {
                Self::check_arity(callee, 2, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                let new_len = self.heap.try_vec_push(h, args[1].clone())?;
                RuntimeValue::U64(new_len as u64)
            }
            "vec_pop" => {
                Self::check_arity(callee, 1, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                let popped = self.heap.try_vec_pop(h)?;
                self.alloc_option_value(popped)
            }
            "vec_get" => {
                Self::check_arity(callee, 2, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                let idx = Self::as_u64_bits_arg(&args[1])? as usize;
                self.heap.try_vec_get(h, idx)?
            }
            "vec_set" => {
                Self::check_arity(callee, 3, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                let idx = Self::as_u64_bits_arg(&args[1])? as usize;
                let len = self.heap.try_vec_set(h, idx, args[2].clone())?;
                RuntimeValue::U64(len as u64)
            }
            "vec_clear" => {
                Self::check_arity(callee, 1, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                let len = self.heap.try_vec_clear(h)?;
                RuntimeValue::U64(len as u64)
            }
            "vec_reserve" => {
                Self::check_arity(callee, 2, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                let extra = Self::as_u64_bits_arg(&args[1])? as usize;
                let new_cap = self.heap.try_vec_reserve(h, extra)?;
                RuntimeValue::U64(new_cap as u64)
            }
            "vec_as_slice" => {
                Self::check_arity(callee, 1, args)?;
                let h = Self::as_vec_handle_arg(&args[0])?;
                let elems = self.heap.try_vec_as_slice(h)?;
                RuntimeValue::SliceView(elems)
            }

            // =================================================================
            // AXIOM v7.0: 10 Owned RFC-3629 UTF-8 `Str` Intrinsics
            // =================================================================
            "str_from_utf8" => {
                Self::check_arity(callee, 1, args)?;
                let bytes: Vec<u8> = match &args[0] {
                    RuntimeValue::SliceView(elems) => {
                        let mut out = Vec::with_capacity(elems.len());
                        for elem in elems {
                            let b = Self::as_u64_bits_arg(elem)?;
                            out.push((b & 0xFF) as u8);
                        }
                        out
                    }
                    RuntimeValue::VecHandle(h) => {
                        let elems = self.heap.try_vec_as_slice(*h)?;
                        let mut out = Vec::with_capacity(elems.len());
                        for elem in &elems {
                            let b = Self::as_u64_bits_arg(elem)?;
                            out.push((b & 0xFF) as u8);
                        }
                        out
                    }
                    RuntimeValue::String(s) => s.as_bytes().to_vec(),
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "&[u8]".into(),
                            found: other.type_name().into(),
                        })
                    }
                };
                match self.heap.try_alloc_str_from_utf8(&bytes)? {
                    Ok(sh) => self.alloc_result_value(Ok(RuntimeValue::StrHandle(sh))),
                    Err(offset) => {
                        self.alloc_result_value(Err(RuntimeValue::U64(offset as u64)))
                    }
                }
            }
            "str_len" => {
                Self::check_arity(callee, 1, args)?;
                match &args[0] {
                    RuntimeValue::StrHandle(h) => RuntimeValue::U64(self.heap.str_len(*h)? as u64),
                    RuntimeValue::String(s) => RuntimeValue::U64(s.len() as u64),
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "Str".into(),
                            found: other.type_name().into(),
                        })
                    }
                }
            }
            "str_byte_at" => {
                Self::check_arity(callee, 2, args)?;
                let idx = Self::as_u64_bits_arg(&args[1])? as usize;
                match &args[0] {
                    RuntimeValue::StrHandle(h) => {
                        RuntimeValue::U64(self.heap.try_str_byte_at(*h, idx)? as u64)
                    }
                    RuntimeValue::String(s) => {
                        let b = s.as_bytes().get(idx).copied().ok_or_else(|| {
                            EvalError::IndexOutOfBounds {
                                kind: "Str".into(),
                                index: idx,
                                len: s.len(),
                            }
                        })?;
                        RuntimeValue::U64(b as u64)
                    }
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "Str".into(),
                            found: other.type_name().into(),
                        })
                    }
                }
            }
            "str_eq" => {
                Self::check_arity(callee, 2, args)?;
                match (&args[0], &args[1]) {
                    (RuntimeValue::StrHandle(a), RuntimeValue::StrHandle(b)) => {
                        RuntimeValue::Bool(self.heap.try_str_eq(*a, *b)?)
                    }
                    (a, b) => {
                        let sa = self.read_str_arg(a)?;
                        let sb = self.read_str_arg(b)?;
                        RuntimeValue::Bool(sa == sb)
                    }
                }
            }
            "str_concat" => {
                Self::check_arity(callee, 2, args)?;
                match (&args[0], &args[1]) {
                    (RuntimeValue::StrHandle(a), RuntimeValue::StrHandle(b)) => {
                        RuntimeValue::StrHandle(self.heap.try_str_concat(*a, *b)?)
                    }
                    (RuntimeValue::StrHandle(a), RuntimeValue::String(b)) => {
                        RuntimeValue::StrHandle(self.heap.try_str_concat_str(*a, b)?)
                    }
                    (RuntimeValue::String(a), b) => {
                        let sb = self.read_str_arg(b)?;
                        let combined = format!("{a}{sb}");
                        RuntimeValue::StrHandle(self.heap.alloc_str(&combined)?)
                    }
                    (other, _) => {
                        return Err(EvalError::TypeMismatch {
                            expected: "Str".into(),
                            found: other.type_name().into(),
                        })
                    }
                }
            }
            "str_slice" => {
                Self::check_arity(callee, 3, args)?;
                let start = Self::as_u64_bits_arg(&args[1])? as usize;
                let end = Self::as_u64_bits_arg(&args[2])? as usize;
                match &args[0] {
                    RuntimeValue::StrHandle(h) => {
                        RuntimeValue::StrHandle(self.heap.try_str_slice(*h, start, end)?)
                    }
                    RuntimeValue::String(s) => {
                        let len = s.len();
                        if start > end || end > len {
                            return Err(EvalError::IndexOutOfBounds {
                                kind: "Str".into(),
                                index: if start > end { start } else { end },
                                len,
                            });
                        }
                        if !s.is_char_boundary(start) {
                            return Err(EvalError::InvalidUtf8Boundary { index: start, len });
                        }
                        if !s.is_char_boundary(end) {
                            return Err(EvalError::InvalidUtf8Boundary { index: end, len });
                        }
                        RuntimeValue::StrHandle(self.heap.alloc_str(&s[start..end])?)
                    }
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "Str".into(),
                            found: other.type_name().into(),
                        })
                    }
                }
            }
            "str_find" => {
                Self::check_arity(callee, 2, args)?;
                let pos = match (&args[0], &args[1]) {
                    (RuntimeValue::StrHandle(h), RuntimeValue::StrHandle(n)) => {
                        self.heap.try_str_find(*h, *n)?
                    }
                    (h, n) => {
                        let hs = self.read_str_arg(h)?;
                        let ns = self.read_str_arg(n)?;
                        hs.find(&ns)
                    }
                };
                self.alloc_option_value(pos.map(|idx| RuntimeValue::U64(idx as u64)))
            }
            "str_starts_with" => {
                Self::check_arity(callee, 2, args)?;
                match (&args[0], &args[1]) {
                    (RuntimeValue::StrHandle(s), RuntimeValue::StrHandle(p)) => {
                        RuntimeValue::Bool(self.heap.try_str_starts_with(*s, *p)?)
                    }
                    (s, p) => {
                        let ss = self.read_str_arg(s)?;
                        let ps = self.read_str_arg(p)?;
                        RuntimeValue::Bool(ss.starts_with(&ps))
                    }
                }
            }
            "str_parse_u64" => {
                Self::check_arity(callee, 1, args)?;
                let parsed = match &args[0] {
                    RuntimeValue::StrHandle(h) => self.heap.try_str_parse_u64(*h)?,
                    RuntimeValue::String(s) => parse_strict_u64_str(s),
                    other => {
                        return Err(EvalError::TypeMismatch {
                            expected: "Str".into(),
                            found: other.type_name().into(),
                        })
                    }
                };
                match parsed {
                    Ok(n) => self.alloc_result_value(Ok(RuntimeValue::U64(n))),
                    Err(code) => self.alloc_result_value(Err(RuntimeValue::U64(code))),
                }
            }
            "str_from_u64" => {
                Self::check_arity(callee, 1, args)?;
                let n = Self::as_u64_bits_arg(&args[0])?;
                RuntimeValue::StrHandle(self.heap.alloc_str_from_u64(n)?)
            }

            // =================================================================
            // AXIOM v7.0: 7 WASI 0.2 Capability I/O Intrinsics (Fail-Closed)
            // =================================================================
            "fs_read_str" => {
                Self::check_arity(callee, 2, args)?;
                Self::verify_cap_arg(callee, "fs.read", &args[0])?;
                let path = self.read_str_arg(&args[1])?;
                if let Some(contents) = self.wasi.fs_files.get(&path).cloned() {
                    let sh = self.heap.alloc_str(&contents)?;
                    self.alloc_result_value(Ok(RuntimeValue::StrHandle(sh)))
                } else {
                    self.alloc_result_value(Err(RuntimeValue::U64(404)))
                }
            }
            "fs_write_str" => {
                Self::check_arity(callee, 3, args)?;
                Self::verify_cap_arg(callee, "fs.write", &args[0])?;
                let path = self.read_str_arg(&args[1])?;
                let data = self.read_str_arg(&args[2])?;
                let written = data.len() as u64;
                self.wasi.fs_files.insert(path, data);
                self.alloc_result_value(Ok(RuntimeValue::U64(written)))
            }
            "http_get" => {
                Self::check_arity(callee, 2, args)?;
                Self::verify_cap_arg(callee, "net.http", &args[0])?;
                let url = self.read_str_arg(&args[1])?;
                if let Some(resp) = self.wasi.http_get_routes.get(&url).cloned() {
                    let sh = self.heap.alloc_str(&resp)?;
                    self.alloc_result_value(Ok(RuntimeValue::StrHandle(sh)))
                } else {
                    self.alloc_result_value(Err(RuntimeValue::U64(404)))
                }
            }
            "http_post" => {
                Self::check_arity(callee, 3, args)?;
                Self::verify_cap_arg(callee, "net.http", &args[0])?;
                let url = self.read_str_arg(&args[1])?;
                let body = self.read_str_arg(&args[2])?;
                self.wasi.http_post_log.push((url.clone(), body));
                if let Some(resp) = self.wasi.http_post_routes.get(&url).cloned() {
                    let sh = self.heap.alloc_str(&resp)?;
                    self.alloc_result_value(Ok(RuntimeValue::StrHandle(sh)))
                } else {
                    self.alloc_result_value(Err(RuntimeValue::U64(404)))
                }
            }
            "io_print" => {
                Self::check_arity(callee, 2, args)?;
                Self::verify_cap_arg(callee, "io", &args[0])?;
                let msg = self.read_str_arg(&args[1])?;
                let n = msg.len() as u64;
                self.wasi.stdout_log.push(msg);
                RuntimeValue::U64(n)
            }
            "io_read_line" => {
                Self::check_arity(callee, 1, args)?;
                Self::verify_cap_arg(callee, "io", &args[0])?;
                if let Some(line) = self.wasi.stdin_lines.pop_front() {
                    let sh = self.heap.alloc_str(&line)?;
                    self.alloc_result_value(Ok(RuntimeValue::StrHandle(sh)))
                } else {
                    self.alloc_result_value(Err(RuntimeValue::U64(0)))
                }
            }
            "clock_now_ms" => {
                Self::check_arity(callee, 1, args)?;
                Self::verify_cap_arg(callee, "clock", &args[0])?;
                RuntimeValue::U64(self.wasi.clock_ms)
            }
            _ => return Ok(None),
        };
        Ok(Some(res))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_eval_arithmetic_and_logic() {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![],
        };
        let mut interp = WireInterpreter::new(&module);
        let mut frame = Frame::new();

        // 10 + 20
        let add = WireExpr::Add(
            Box::new(WireExpr::ConstI64(10)),
            Box::new(WireExpr::ConstI64(20)),
        );
        assert_eq!(interp.eval_expr(&add, &mut frame), Ok(RuntimeValue::I64(30)));

        // 100 - 35
        let sub = WireExpr::Sub(
            Box::new(WireExpr::ConstI64(100)),
            Box::new(WireExpr::ConstI64(35)),
        );
        assert_eq!(interp.eval_expr(&sub, &mut frame), Ok(RuntimeValue::I64(65)));

        // 6 * 7
        let mul = WireExpr::Mul(
            Box::new(WireExpr::ConstI64(6)),
            Box::new(WireExpr::ConstI64(7)),
        );
        assert_eq!(interp.eval_expr(&mul, &mut frame), Ok(RuntimeValue::I64(42)));

        // Comparisons: 10 <= 20, 20 <= 10
        let le_t = WireExpr::Le(
            Box::new(WireExpr::ConstI64(10)),
            Box::new(WireExpr::ConstI64(20)),
        );
        assert_eq!(interp.eval_expr(&le_t, &mut frame), Ok(RuntimeValue::Bool(true)));

        let le_f = WireExpr::Le(
            Box::new(WireExpr::ConstI64(20)),
            Box::new(WireExpr::ConstI64(10)),
        );
        assert_eq!(interp.eval_expr(&le_f, &mut frame), Ok(RuntimeValue::Bool(false)));

        // Binary operations: / and %
        let div = WireExpr::Binary(
            "/".into(),
            Box::new(WireExpr::ConstI64(100)),
            Box::new(WireExpr::ConstI64(4)),
        );
        assert_eq!(interp.eval_expr(&div, &mut frame), Ok(RuntimeValue::I64(25)));

        let rem = WireExpr::Binary(
            "%".into(),
            Box::new(WireExpr::ConstI64(17)),
            Box::new(WireExpr::ConstI64(5)),
        );
        assert_eq!(interp.eval_expr(&rem, &mut frame), Ok(RuntimeValue::I64(2)));
    }

    #[test]
    fn test_eval_let_let_mut_assign_mut() {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![],
        };
        let mut interp = WireInterpreter::new(&module);
        let mut frame = Frame::new();

        // let x = 10 in let y = 20 in x + y
        let expr = WireExpr::Let(
            Box::new(WireExpr::ConstI64(10)),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::ConstI64(20)),
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::Var(1)), // x
                    Box::new(WireExpr::Var(0)), // y
                )),
            )),
        );
        assert_eq!(interp.eval_expr(&expr, &mut frame), Ok(RuntimeValue::I64(30)));

        // let mut x = 5 in x := 15 in x + 1
        let mut_expr = WireExpr::LetMut(
            Box::new(WireExpr::ConstI64(5)),
            Box::new(WireExpr::AssignMut(
                0,
                Box::new(WireExpr::ConstI64(15)),
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstI64(1)),
                )),
            )),
        );
        assert_eq!(interp.eval_expr(&mut_expr, &mut frame), Ok(RuntimeValue::I64(16)));
    }

    #[test]
    fn test_eval_gamma() {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![],
        };
        let mut interp = WireInterpreter::new(&module);
        let mut frame = Frame::new();

        let gamma_true = WireExpr::Gamma(
            Box::new(WireExpr::ConstBool(true)),
            Box::new(WireExpr::ConstI64(1)),
            Box::new(WireExpr::ConstI64(2)),
        );
        assert_eq!(interp.eval_expr(&gamma_true, &mut frame), Ok(RuntimeValue::I64(1)));

        let gamma_false = WireExpr::Gamma(
            Box::new(WireExpr::ConstBool(false)),
            Box::new(WireExpr::ConstI64(1)),
            Box::new(WireExpr::ConstI64(2)),
        );
        assert_eq!(interp.eval_expr(&gamma_false, &mut frame), Ok(RuntimeValue::I64(2)));
    }

    #[test]
    fn test_eval_theta_loop() {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![],
        };
        let mut interp = WireInterpreter::new(&module);
        let mut frame = Frame::new();

        // i from 10 down to 0:
        let single_theta = WireExpr::DialectOp {
            dialect: "core".into(),
            op: "theta".into(),
            args: vec![
                WireExpr::ConstI64(10), // init
                WireExpr::Binary(       // cond: i > 0
                    ">".into(),
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstI64(0)),
                ),
                WireExpr::Sub(          // step: i - 1
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstI64(1)),
                ),
            ],
            attrs: vec![],
        };

        assert_eq!(
            interp.eval_expr(&single_theta, &mut frame),
            Ok(RuntimeValue::I64(0))
        );
    }

    #[test]
    fn test_eval_region_scope() {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![],
        };
        let mut interp = WireInterpreter::new(&module);
        let mut frame = Frame::new();

        // reg r { region_alloc(r, "Slice", [1, 2, 3]); 42 }
        let scope_expr = WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Block(vec![
                WireExpr::RegionAlloc(
                    "r".into(),
                    "Slice".into(),
                    vec![
                        WireExpr::ConstI64(1),
                        WireExpr::ConstI64(2),
                        WireExpr::ConstI64(3),
                    ],
                ),
                WireExpr::ConstI64(42),
            ])),
        );

        assert_eq!(
            interp.eval_expr(&scope_expr, &mut frame),
            Ok(RuntimeValue::I64(42))
        );

        // Region should have rolled back
        let region = interp.regions.get("r").unwrap();
        assert_eq!(region.used_bytes(), 0);
        assert_eq!(region.generation(), 1);
    }

    #[test]
    fn test_eval_nested_region_scopes() {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![],
        };
        let mut interp = WireInterpreter::new(&module);
        let mut frame = Frame::new();

        // reg r {
        //   let outer_ptr = alloc_bytes(r);
        //   reg r {
        //     let inner_ptr = alloc_bytes(r);
        //     10
        //   } + 32
        // }
        let nested_scope = WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Slice".into(),
                    vec![WireExpr::ConstI64(100), WireExpr::ConstI64(200)],
                )),
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::RegionScope(
                        "r".into(),
                        Box::new(WireExpr::Block(vec![
                            WireExpr::RegionAlloc(
                                "r".into(),
                                "Slice".into(),
                                vec![WireExpr::ConstI64(300)],
                            ),
                            WireExpr::ConstI64(10),
                        ])),
                    )),
                    Box::new(WireExpr::ConstI64(32)),
                )),
            )),
        );

        assert_eq!(
            interp.eval_expr(&nested_scope, &mut frame),
            Ok(RuntimeValue::I64(42))
        );

        // Entire region rolled back to 0 on exit from outer scope
        let region = interp.regions.get("r").unwrap();
        assert_eq!(region.used_bytes(), 0);
    }

    #[test]
    fn test_eval_reuse_layout_mismatch_rejected() {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![],
        };
        let mut interp = WireInterpreter::new(&module);
        let mut frame = Frame::new();

        // 1. Allocate a Node with 3 fields: Node(1, 2, 3)
        let addr = interp.heap.alloc_ctor(
            "Node",
            vec![
                RuntimeValue::I64(1),
                RuntimeValue::I64(2),
                RuntimeValue::I64(3),
            ],
        );
        frame.push(RuntimeValue::HeapPtr(addr));

        // 2. DropReuse(0) -> reserves the 3-field slot
        // 3. Reuse(0, "Pair", [10, 20]) -> 2 fields instead of 3 -> LayoutMismatch!
        let expr = WireExpr::Block(vec![
            WireExpr::DropReuse(0),
            WireExpr::Reuse(
                0,
                "Pair".into(),
                vec![WireExpr::ConstI64(10), WireExpr::ConstI64(20)],
            ),
        ]);

        let err = interp.eval_expr(&expr, &mut frame).unwrap_err();
        match err {
            EvalError::LayoutMismatch {
                expected,
                actual,
                ctor,
                ..
            } => {
                assert_eq!(expected, 3);
                assert_eq!(actual, 2);
                assert_eq!(ctor, "Pair");
            }
            other => panic!("Expected EvalError::LayoutMismatch, got {other:?}"),
        }
    }
}


