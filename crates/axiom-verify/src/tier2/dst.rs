#![forbid(unsafe_code)]

use crate::tier1::counterexample::{eval_binop, ConcreteVal};
use axiom_codec::wire::ast::{WireExpr, WireFunc};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

/// High-performance deterministic SplitMix64 PRNG.
/// Generates identical pseudorandom streams from a 64-bit seed across all platforms.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SplitMix64 {
    pub state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    pub fn next_i64(&mut self) -> i64 {
        self.next_u64() as i64
    }

    pub fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) != 0
    }

    pub fn gen_range_i64(&mut self, low: i64, high: i64) -> i64 {
        if low >= high {
            return low;
        }
        let span = ((high as i128) - (low as i128)) as u128;
        let offset = if span <= (u64::MAX as u128) {
            (self.next_u64() as u128) % span
        } else {
            let hi = self.next_u64() as u128;
            let lo = self.next_u64() as u128;
            ((hi << 64) | lo) % span
        };
        ((low as i128) + (offset as i128)) as i64
    }

    pub fn gen_range_u64(&mut self, low: u64, high: u64) -> u64 {
        if low >= high {
            return low;
        }
        low + (self.next_u64() % (high - low))
    }
}

/// Virtualized monotonic instruction/event clock.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct VirtualClock {
    ticks: u64,
}

impl VirtualClock {
    pub fn new() -> Self {
        Self { ticks: 0 }
    }

    pub fn with_ticks(ticks: u64) -> Self {
        Self { ticks }
    }

    pub fn tick(&mut self) -> u64 {
        self.ticks = self.ticks.saturating_add(1);
        self.ticks
    }

    pub fn advance(&mut self, delta: u64) -> u64 {
        self.ticks = self.ticks.saturating_add(delta);
        self.ticks
    }

    pub fn current_tick(&self) -> u64 {
        self.ticks
    }
}

/// Simulated fault categories injected deterministically during DST.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FaultKind {
    GasExhaustion,
    RegionOom,
    FfiTimeout,
    BitFlip,
}

impl FaultKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::GasExhaustion => "GasExhaustion",
            Self::RegionOom => "RegionOom",
            Self::FfiTimeout => "FfiTimeout",
            Self::BitFlip => "BitFlip",
        }
    }
}

impl fmt::Display for FaultKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

/// Deterministic schedule of faults mapped by virtual clock tick.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FaultSchedule {
    pub point_faults: BTreeMap<u64, FaultKind>,
    pub max_faults: usize,
}

impl FaultSchedule {
    pub fn new() -> Self {
        Self {
            point_faults: BTreeMap::new(),
            max_faults: usize::MAX,
        }
    }

    pub fn with_point_fault(mut self, tick: u64, fault: FaultKind) -> Self {
        self.point_faults.insert(tick, fault);
        self
    }

    pub fn generate_deterministic(seed: u64, total_ticks: u64, fault_count: usize) -> Self {
        let mut prng = SplitMix64::new(seed);
        let mut faults = BTreeMap::new();
        if total_ticks > 0 && fault_count > 0 {
            for _ in 0..fault_count {
                let tick = prng.gen_range_u64(1, total_ticks + 1);
                let kind_idx = prng.gen_range_u64(0, 4);
                let kind = match kind_idx {
                    0 => FaultKind::GasExhaustion,
                    1 => FaultKind::RegionOom,
                    2 => FaultKind::FfiTimeout,
                    _ => FaultKind::BitFlip,
                };
                faults.insert(tick, kind);
            }
        }
        Self {
            point_faults: faults,
            max_faults: fault_count,
        }
    }

    pub fn should_fault(&self, tick: u64) -> Option<FaultKind> {
        self.point_faults.get(&tick).copied()
    }
}

/// Single event recorded in the deterministic simulation trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceEvent {
    pub tick: u64,
    pub event_kind: String,
    pub detail: String,
    pub state_digest: [u8; 32],
}

/// Recorded trace of a complete simulation execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimulationTrace {
    pub seed: u64,
    pub events: Vec<TraceEvent>,
}

impl SimulationTrace {
    pub fn compute_blake3(&self) -> [u8; 32] {
        let mut hasher = blake3::Hasher::new();
        hasher.update(&self.seed.to_le_bytes());
        for ev in &self.events {
            hasher.update(&ev.tick.to_le_bytes());
            hasher.update(ev.event_kind.as_bytes());
            hasher.update(ev.detail.as_bytes());
            hasher.update(&ev.state_digest);
        }
        *hasher.finalize().as_bytes()
    }
}

/// Final outcome of a simulation execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SimulationOutcome {
    Success(ConcreteVal),
    FaultInjected { tick: u64, fault: FaultKind },
    ContractViolation { clause: String },
    Trap(String),
}

/// Complete report of a DST execution run.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimulationReport {
    pub seed: u64,
    pub total_ticks: u64,
    pub outcome: SimulationOutcome,
    pub trace_len: usize,
    pub blake3_digest: String,
    pub injected_faults: Vec<(u64, FaultKind)>,
}

/// Configuration options for the Deterministic Simulation Testing Engine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DstConfig {
    pub gas_limit: u64,
    pub max_call_depth: usize,
    pub record_full_trace: bool,
}

impl Default for DstConfig {
    fn default() -> Self {
        Self {
            gas_limit: 100_000,
            max_call_depth: 256,
            record_full_trace: true,
        }
    }
}

/// Matrix verification report over many deterministic runs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeterministicMatrixReport {
    pub total_runs: usize,
    pub distinct_seeds: usize,
    pub identical_traces_verified: bool,
    pub outcomes_histogram: BTreeMap<String, usize>,
    pub duration_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DstError {
    ExecutionTrap(String),
    EvalError(String),
}

impl fmt::Display for DstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ExecutionTrap(s) => write!(f, "Simulation execution trapped: {s}"),
            Self::EvalError(s) => write!(f, "Evaluation error: {s}"),
        }
    }
}

impl std::error::Error for DstError {}

enum DstFlow {
    Val(ConcreteVal),
    Return(ConcreteVal),
}

impl DstFlow {
    fn into_val(self) -> ConcreteVal {
        match self {
            Self::Val(v) | Self::Return(v) => v,
        }
    }
}

/// Deterministic Simulation Testing Engine.
pub struct DstEngine {
    pub config: DstConfig,
}

impl Default for DstEngine {
    fn default() -> Self {
        Self::new(DstConfig::default())
    }
}

impl DstEngine {
    pub fn new(config: DstConfig) -> Self {
        Self { config }
    }

    /// Executes a `WireFunc` under virtual clock and deterministic fault schedule.
    pub fn run_simulation(
        &self,
        func: &WireFunc,
        inputs: &[ConcreteVal],
        seed: u64,
        schedule: &FaultSchedule,
    ) -> SimulationReport {
        let mut clock = VirtualClock::new();
        let mut gas_remaining = self.config.gas_limit;
        let mut events = Vec::new();
        let mut injected_faults = Vec::new();

        // 1. Evaluate `requires` contracts (`ret` NOT in scope)
        for req in &func.requires {
            let mut req_env = inputs.to_vec();
            let res = self
                .eval_flow(
                    req,
                    &mut req_env,
                    None,
                    &mut clock,
                    &mut gas_remaining,
                    schedule,
                    &mut events,
                    &mut injected_faults,
                )
                .map(DstFlow::into_val);
            match res {
                Ok(ConcreteVal::Bool(true)) => {}
                Ok(ConcreteVal::Bool(false)) => {
                    return SimulationReport {
                        seed,
                        total_ticks: clock.current_tick(),
                        outcome: SimulationOutcome::ContractViolation {
                            clause: format!("{req:?}"),
                        },
                        trace_len: events.len(),
                        blake3_digest: hex::encode(
                            SimulationTrace { seed, events }.compute_blake3(),
                        ),
                        injected_faults,
                    };
                }
                Err(outcome) => {
                    return SimulationReport {
                        seed,
                        total_ticks: clock.current_tick(),
                        outcome,
                        trace_len: events.len(),
                        blake3_digest: hex::encode(
                            SimulationTrace { seed, events }.compute_blake3(),
                        ),
                        injected_faults,
                    };
                }
                _ => {}
            }
        }

        // 2. Evaluate function body
        let mut env = inputs.to_vec();
        let body_res = self
            .eval_flow(
                &func.body,
                &mut env,
                None,
                &mut clock,
                &mut gas_remaining,
                schedule,
                &mut events,
                &mut injected_faults,
            )
            .map(DstFlow::into_val);

        let final_val = match body_res {
            Ok(v) => v,
            Err(outcome) => {
                return SimulationReport {
                    seed,
                    total_ticks: clock.current_tick(),
                    outcome,
                    trace_len: events.len(),
                    blake3_digest: hex::encode(SimulationTrace { seed, events }.compute_blake3()),
                    injected_faults,
                };
            }
        };

        // 3. Evaluate `ensures` contracts (`ret` passed out-of-band so parameter de Bruijn indices NEVER shift!)
        let mut ensures_env = inputs.to_vec();
        for ens in &func.ensures {
            let res = self
                .eval_flow(
                    ens,
                    &mut ensures_env,
                    Some(&final_val),
                    &mut clock,
                    &mut gas_remaining,
                    schedule,
                    &mut events,
                    &mut injected_faults,
                )
                .map(DstFlow::into_val);
            match res {
                Ok(ConcreteVal::Bool(true)) => {}
                Ok(ConcreteVal::Bool(false)) => {
                    return SimulationReport {
                        seed,
                        total_ticks: clock.current_tick(),
                        outcome: SimulationOutcome::ContractViolation {
                            clause: format!("{ens:?}"),
                        },
                        trace_len: events.len(),
                        blake3_digest: hex::encode(
                            SimulationTrace { seed, events }.compute_blake3(),
                        ),
                        injected_faults,
                    };
                }
                Err(outcome) => {
                    return SimulationReport {
                        seed,
                        total_ticks: clock.current_tick(),
                        outcome,
                        trace_len: events.len(),
                        blake3_digest: hex::encode(
                            SimulationTrace { seed, events }.compute_blake3(),
                        ),
                        injected_faults,
                    };
                }
                _ => {}
            }
        }

        let trace = SimulationTrace { seed, events };
        let blake3_digest = hex::encode(trace.compute_blake3());

        SimulationReport {
            seed,
            total_ticks: clock.current_tick(),
            outcome: SimulationOutcome::Success(final_val),
            trace_len: trace.events.len(),
            blake3_digest,
            injected_faults,
        }
    }

    /// Runs repetitions of identical seed, asserting 100% byte-for-byte trace determinism.
    pub fn verify_determinism_reproducibility(
        &self,
        func: &WireFunc,
        inputs: &[ConcreteVal],
        seed: u64,
        repetitions: usize,
    ) -> bool {
        let schedule = FaultSchedule::new();
        let baseline = self.run_simulation(func, inputs, seed, &schedule);

        for _ in 1..repetitions {
            let next_run = self.run_simulation(func, inputs, seed, &schedule);
            if next_run.blake3_digest != baseline.blake3_digest
                || next_run.total_ticks != baseline.total_ticks
            {
                return false;
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_flow(
        &self,
        expr: &WireExpr,
        env: &mut Vec<ConcreteVal>,
        ret_val: Option<&ConcreteVal>,
        clock: &mut VirtualClock,
        gas_remaining: &mut u64,
        schedule: &FaultSchedule,
        events: &mut Vec<TraceEvent>,
        injected_faults: &mut Vec<(u64, FaultKind)>,
    ) -> Result<DstFlow, SimulationOutcome> {
        let tick = clock.tick();

        if *gas_remaining == 0 {
            return Err(SimulationOutcome::FaultInjected {
                tick,
                fault: FaultKind::GasExhaustion,
            });
        }
        *gas_remaining -= 1;

        if let Some(fault) = schedule.should_fault(tick) {
            injected_faults.push((tick, fault));
            match fault {
                FaultKind::GasExhaustion | FaultKind::RegionOom | FaultKind::FfiTimeout => {
                    return Err(SimulationOutcome::FaultInjected { tick, fault });
                }
                FaultKind::BitFlip => {}
            }
        }

        macro_rules! step_val {
            ($e:expr) => {
                match self.eval_flow(
                    $e,
                    env,
                    ret_val,
                    clock,
                    gas_remaining,
                    schedule,
                    events,
                    injected_faults,
                )? {
                    DstFlow::Val(v) => v,
                    ret @ DstFlow::Return(_) => return Ok(ret),
                }
            };
        }

        let mut val = match expr {
            WireExpr::ConstI64(n) => ConcreteVal::I64(*n),
            WireExpr::ConstU64(n) | WireExpr::ConstF64(n) => ConcreteVal::U64(*n),
            WireExpr::ConstBool(b) => ConcreteVal::Bool(*b),
            WireExpr::ConstUnit
            | WireExpr::Dup(_)
            | WireExpr::Drop(_)
            | WireExpr::DropReuse(_) => ConcreteVal::Unit,
            WireExpr::StringLit(s) => ConcreteVal::String(s.clone()),
            WireExpr::Var(idx) => {
                let depth = env.len();
                let i = *idx as usize;
                if i < depth {
                    env[depth - 1 - i].clone()
                } else {
                    return Err(SimulationOutcome::Trap(format!("Unbound Var({idx})")));
                }
            }
            WireExpr::FreeVar(name) => {
                if name == "ret" {
                    if let Some(rv) = ret_val {
                        rv.clone()
                    } else {
                        return Err(SimulationOutcome::Trap(
                            "FreeVar(ret) evaluated outside ensures scope".into(),
                        ));
                    }
                } else {
                    return Err(SimulationOutcome::Trap(format!("Unbound FreeVar({name})")));
                }
            }
            WireExpr::Add(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                eval_binop("+", lv, rv).map_err(|e| SimulationOutcome::Trap(e.to_string()))?
            }
            WireExpr::Sub(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                eval_binop("-", lv, rv).map_err(|e| SimulationOutcome::Trap(e.to_string()))?
            }
            WireExpr::Mul(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                eval_binop("*", lv, rv).map_err(|e| SimulationOutcome::Trap(e.to_string()))?
            }
            WireExpr::Le(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                eval_binop("<=", lv, rv).map_err(|e| SimulationOutcome::Trap(e.to_string()))?
            }
            WireExpr::Eq(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                eval_binop("==", lv, rv).map_err(|e| SimulationOutcome::Trap(e.to_string()))?
            }
            WireExpr::Binary(op, l, r) => {
                if op == "&&" || op == "and" {
                    let lv = step_val!(l);
                    match lv {
                        ConcreteVal::Bool(false) => ConcreteVal::Bool(false),
                        ConcreteVal::Bool(true) => {
                            let rv = step_val!(r);
                            eval_binop("&&", ConcreteVal::Bool(true), rv)
                                .map_err(|e| SimulationOutcome::Trap(e.to_string()))?
                        }
                        _ => return Err(SimulationOutcome::Trap("Type mismatch in &&".into())),
                    }
                } else if op == "||" || op == "or" {
                    let lv = step_val!(l);
                    match lv {
                        ConcreteVal::Bool(true) => ConcreteVal::Bool(true),
                        ConcreteVal::Bool(false) => {
                            let rv = step_val!(r);
                            eval_binop("||", ConcreteVal::Bool(false), rv)
                                .map_err(|e| SimulationOutcome::Trap(e.to_string()))?
                        }
                        _ => return Err(SimulationOutcome::Trap("Type mismatch in ||".into())),
                    }
                } else {
                    let lv = step_val!(l);
                    let rv = step_val!(r);
                    eval_binop(op, lv, rv).map_err(|e| SimulationOutcome::Trap(e.to_string()))?
                }
            }
            WireExpr::Unary(op, inner) => {
                let v = step_val!(inner);
                match op.as_str() {
                    "-" => match v {
                        ConcreteVal::I64(n) => ConcreteVal::I64(n.wrapping_neg()),
                        ConcreteVal::U64(n) => ConcreteVal::U64(n.wrapping_neg()),
                        _ => return Err(SimulationOutcome::Trap("Unary - on non-integer".into())),
                    },
                    "~" => match v {
                        ConcreteVal::I64(n) => ConcreteVal::I64(!n),
                        ConcreteVal::U64(n) => ConcreteVal::U64(!n),
                        _ => return Err(SimulationOutcome::Trap("Unary ~ on non-integer".into())),
                    },
                    "!" | "not" => match v {
                        ConcreteVal::Bool(b) => ConcreteVal::Bool(!b),
                        ConcreteVal::I64(n) if op == "!" => ConcreteVal::I64(!n),
                        ConcreteVal::U64(n) if op == "!" => ConcreteVal::U64(!n),
                        _ => return Err(SimulationOutcome::Trap("Unary ! type mismatch".into())),
                    },
                    _ => return Err(SimulationOutcome::Trap(format!("Unsupported unary op '{op}'"))),
                }
            }
            WireExpr::RegionScope(_, body) => {
                return self.eval_flow(
                    body,
                    env,
                    ret_val,
                    clock,
                    gas_remaining,
                    schedule,
                    events,
                    injected_faults,
                );
            }
            WireExpr::Let(val_expr, body_expr) | WireExpr::LetMut(val_expr, body_expr) => {
                let v = step_val!(val_expr);
                env.push(v);
                let res = self.eval_flow(
                    body_expr,
                    env,
                    ret_val,
                    clock,
                    gas_remaining,
                    schedule,
                    events,
                    injected_faults,
                );
                env.pop();
                return res;
            }
            WireExpr::AssignMut(target, val_expr, body_expr) => {
                let v = step_val!(val_expr);
                let t_idx = *target as usize;
                if t_idx >= env.len() {
                    return Err(SimulationOutcome::Trap(format!(
                        "Unbound AssignMut({target})"
                    )));
                }
                let pos = env.len() - 1 - t_idx;
                let prev = std::mem::replace(&mut env[pos], v);
                let res = self.eval_flow(
                    body_expr,
                    env,
                    ret_val,
                    clock,
                    gas_remaining,
                    schedule,
                    events,
                    injected_faults,
                );
                env[pos] = prev;
                return res;
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                let c_val = step_val!(cond);
                match c_val {
                    ConcreteVal::Bool(true) => {
                        return self.eval_flow(
                            then_b,
                            env,
                            ret_val,
                            clock,
                            gas_remaining,
                            schedule,
                            events,
                            injected_faults,
                        );
                    }
                    ConcreteVal::Bool(false) => {
                        return self.eval_flow(
                            else_b,
                            env,
                            ret_val,
                            clock,
                            gas_remaining,
                            schedule,
                            events,
                            injected_faults,
                        );
                    }
                    _ => return Err(SimulationOutcome::Trap("Gamma condition non-bool".into())),
                }
            }
            WireExpr::Ret(inner) => {
                let mut rv = step_val!(inner);
                if schedule.should_fault(tick) == Some(FaultKind::BitFlip) {
                    rv = match rv {
                        ConcreteVal::I64(n) => ConcreteVal::I64(n ^ 1),
                        ConcreteVal::U64(n) => ConcreteVal::U64(n ^ 1),
                        ConcreteVal::Bool(b) => ConcreteVal::Bool(!b),
                        other => other,
                    };
                }
                if self.config.record_full_trace {
                    let state_str = format!("{rv:?}");
                    events.push(TraceEvent {
                        tick,
                        event_kind: "eval_ret".into(),
                        detail: state_str.clone(),
                        state_digest: *blake3::hash(state_str.as_bytes()).as_bytes(),
                    });
                }
                return Ok(DstFlow::Return(rv));
            }
            WireExpr::Block(stmts) => {
                let mut last = ConcreteVal::Unit;
                for s in stmts {
                    match self.eval_flow(
                        s,
                        env,
                        ret_val,
                        clock,
                        gas_remaining,
                        schedule,
                        events,
                        injected_faults,
                    )? {
                        DstFlow::Val(v) => last = v,
                        ret @ DstFlow::Return(_) => return Ok(ret),
                    }
                }
                last
            }
            _ => return Err(SimulationOutcome::Trap(format!("Unhandled expression: {expr:?}"))),
        };

        if schedule.should_fault(tick) == Some(FaultKind::BitFlip) {
            val = match val {
                ConcreteVal::I64(n) => ConcreteVal::I64(n ^ 1),
                ConcreteVal::U64(n) => ConcreteVal::U64(n ^ 1),
                ConcreteVal::Bool(b) => ConcreteVal::Bool(!b),
                other => other,
            };
        }

        if self.config.record_full_trace {
            let state_str = format!("{val:?}");
            events.push(TraceEvent {
                tick,
                event_kind: "eval_node".into(),
                detail: state_str.clone(),
                state_digest: *blake3::hash(state_str.as_bytes()).as_bytes(),
            });
        }

        Ok(DstFlow::Val(val))
    }
}
