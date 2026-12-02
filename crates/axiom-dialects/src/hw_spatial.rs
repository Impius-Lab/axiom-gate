#![forbid(unsafe_code)]

//! Milestone P3-W1A: Spatial Hardware Dialect (`hw.spatial`)
//! Implements FEAT-P3-15 (structural hardware IR with II=1 and single-writer invariant,
//! Calyx .futil emitter, SystemVerilog .sv emitter, and cycle-accurate RTL simulator).

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// Hardware signal types with bitwidth and signedness metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HwType {
    Clock,
    Reset,
    Bits(u32),
    SignedBits(u32),
    Bool,
}

impl HwType {
    pub fn width(&self) -> u32 {
        match self {
            Self::Clock | Self::Reset | Self::Bool => 1,
            Self::Bits(w) | Self::SignedBits(w) => *w,
        }
    }

    pub fn is_signed(&self) -> bool {
        matches!(self, Self::SignedBits(_))
    }
}

/// Hardware module port direction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PortDirection {
    In,
    Out,
}

/// Boundary module port declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HwPort {
    pub name: String,
    pub direction: PortDirection,
    pub ty: HwType,
}

/// Signal references connecting registers, ports, and ALUs.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Signal {
    Port(String),
    RegOut(String),
    AluOut(String),
    Const(i64, HwType),
}

/// Combinational ALU operation kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AluOp {
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Mux,
    Eq,
    Lt,
}

/// Combinational ALU functional unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HwAlu {
    pub name: String,
    pub op: AluOp,
    pub inputs: Vec<Signal>,
    pub out_ty: HwType,
}

/// Synchronous pipeline register with dedicated clock and reset domains.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HwReg {
    pub name: String,
    pub ty: HwType,
    pub reset_val: i64,
    pub clk_port: String,
    pub rst_port: String,
    pub next_d: Signal,
}

/// Static pipeline stage executing in a single clock cycle ($II = 1$).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PipelineStage {
    pub stage_idx: usize,
    pub name: String,
    pub operations: Vec<StageOp>,
}

/// Operations executed within a pipeline stage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StageOp {
    ComputeAlu(String),
    WriteReg { reg_name: String, src: Signal },
    WritePort { port_name: String, src: Signal },
}

/// Errors occurring during hardware circuit construction, validation, or simulation.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum HwError {
    #[error("Multiple writers detected for register or signal: {0}")]
    MultipleWriters(String),

    #[error("Port not found or invalid: {0}")]
    PortNotFound(String),

    #[error("Clock or reset domain mismatch: {0}")]
    DomainMismatch(String),

    #[error("Bitwidth or type mismatch: expected {expected:?}, found {found:?}")]
    TypeMismatch { expected: HwType, found: HwType },

    #[error("Structural hazard violating II=1: {0}")]
    StructuralHazard(String),

    #[error("Combinational cycle detected in ALU network: {0}")]
    CombinationalLoop(String),

    #[error("Simulation timing violation: {0}")]
    TimingViolation(String),

    #[error("Invalid ALU input arity: {0}")]
    InvalidArity(String),
}

/// Structural hardware circuit representation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpatialCircuit {
    pub name: String,
    pub ports: Vec<HwPort>,
    pub registers: Vec<HwReg>,
    pub alus: Vec<HwAlu>,
    pub stages: Vec<PipelineStage>,
}

fn sign_extend_bits(val: i64, width: u32) -> i64 {
    if width == 0 || width >= 64 {
        val
    } else {
        let shift = 64 - width;
        (val << shift) >> shift
    }
}

fn zero_extend_bits(val: i64, width: u32) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        val as u64
    } else {
        (val as u64) & ((1u64 << width) - 1)
    }
}

fn normalize_hw_value(val: i64, ty: HwType) -> i64 {
    if ty.is_signed() {
        sign_extend_bits(val, ty.width())
    } else {
        zero_extend_bits(val, ty.width()) as i64
    }
}

impl SpatialCircuit {
    fn validate_hw_type(ty: HwType) -> Result<(), HwError> {
        match ty {
            HwType::Bits(w) | HwType::SignedBits(w) if !(1..=64).contains(&w) => {
                Err(HwError::TypeMismatch {
                    expected: if ty.is_signed() {
                        HwType::SignedBits(64)
                    } else {
                        HwType::Bits(64)
                    },
                    found: ty,
                })
            }
            _ => Ok(()),
        }
    }

    fn validate_signal_type(sig: &Signal) -> Result<(), HwError> {
        if let Signal::Const(_, ty) = sig {
            Self::validate_hw_type(*ty)?;
        }
        Ok(())
    }

    /// Resolves the hardware type of a `Signal` within this circuit.
    pub fn signal_type(&self, sig: &Signal) -> Option<HwType> {
        match sig {
            Signal::Port(p) => self
                .ports
                .iter()
                .find(|port| &port.name == p)
                .map(|port| port.ty),
            Signal::RegOut(r) => self
                .registers
                .iter()
                .find(|reg| &reg.name == r)
                .map(|reg| reg.ty),
            Signal::AluOut(a) => self
                .alus
                .iter()
                .find(|alu| &alu.name == a)
                .map(|alu| alu.out_ty),
            Signal::Const(_, ty) => Some(*ty),
        }
    }

    fn alu_is_signed(&self, alu: &HwAlu) -> bool {
        match alu.op {
            AluOp::Eq | AluOp::Lt => {
                alu.out_ty.is_signed()
                    || alu
                        .inputs
                        .iter()
                        .take(2)
                        .any(|s| self.signal_type(s).is_some_and(|t| t.is_signed()))
            }
            AluOp::Shr => {
                alu.out_ty.is_signed()
                    || alu
                        .inputs
                        .first()
                        .and_then(|s| self.signal_type(s))
                        .is_some_and(|t| t.is_signed())
            }
            _ => alu.out_ty.is_signed(),
        }
    }

    fn format_sv_const(v: i64, ty: HwType) -> String {
        let w = ty.width();
        if ty.is_signed() {
            if v < 0 {
                format!("-{w}'sd{}", v.unsigned_abs())
            } else {
                format!("{w}'sd{v}")
            }
        } else {
            format!("{w}'d{}", zero_extend_bits(v, w))
        }
    }

    /// Validates circuit invariants ($II = 1$, single-writer, acyclic combinational paths,
    /// valid bitwidths `1..=64`, exact ALU arities, and referenced ALU/register/port existence).
    pub fn validate(&self) -> Result<(), HwError> {
        // 0. Port Bitwidth & Direction Tables
        let mut clk_ports = HashSet::new();
        let mut rst_ports = HashSet::new();
        let mut out_ports = HashSet::new();

        for port in &self.ports {
            Self::validate_hw_type(port.ty)?;
            match port.direction {
                PortDirection::In => match port.ty {
                    HwType::Clock => {
                        clk_ports.insert(port.name.as_str());
                    }
                    HwType::Reset => {
                        rst_ports.insert(port.name.as_str());
                    }
                    _ => {}
                },
                PortDirection::Out => {
                    out_ports.insert(port.name.as_str());
                }
            }
        }

        // 1. Register Domain & Bitwidth Validation
        let mut reg_names = HashSet::new();
        for reg in &self.registers {
            Self::validate_hw_type(reg.ty)?;
            Self::validate_signal_type(&reg.next_d)?;
            if !reg_names.insert(reg.name.as_str()) {
                return Err(HwError::MultipleWriters(reg.name.clone()));
            }
            if !clk_ports.contains(reg.clk_port.as_str()) {
                return Err(HwError::DomainMismatch(format!(
                    "Register {} references invalid clock port {}",
                    reg.name, reg.clk_port
                )));
            }
            if !rst_ports.contains(reg.rst_port.as_str()) {
                return Err(HwError::DomainMismatch(format!(
                    "Register {} references invalid reset port {}",
                    reg.name, reg.rst_port
                )));
            }
        }

        // 2. ALU Bitwidth, Uniqueness & Exact Input Arity Validation (SWM-046)
        let mut alu_names = HashSet::new();
        for alu in &self.alus {
            Self::validate_hw_type(alu.out_ty)?;
            for inp in &alu.inputs {
                Self::validate_signal_type(inp)?;
            }
            if !alu_names.insert(alu.name.as_str()) {
                return Err(HwError::MultipleWriters(alu.name.clone()));
            }
            if alu.op == AluOp::Mux {
                if alu.inputs.len() != 3 {
                    return Err(HwError::InvalidArity(format!(
                        "AluOp::Mux '{}' requires exactly 3 inputs (cond, tru, fal), found {}",
                        alu.name,
                        alu.inputs.len()
                    )));
                }
            } else if alu.inputs.len() != 2 {
                return Err(HwError::InvalidArity(format!(
                    "ALU '{}' with op {:?} requires exactly 2 inputs, found {}",
                    alu.name,
                    alu.op,
                    alu.inputs.len()
                )));
            }
        }

        // 3. Single-Writer Invariant & Stage Operation Target Validation across Stages
        let mut written_regs = HashSet::new();
        let mut written_ports = HashSet::new();

        for stage in &self.stages {
            for op in &stage.operations {
                match op {
                    StageOp::WriteReg { reg_name, src } => {
                        Self::validate_signal_type(src)?;
                        if !reg_names.contains(reg_name.as_str()) {
                            return Err(HwError::StructuralHazard(format!(
                                "Stage '{}' writes undefined register '{}'",
                                stage.name, reg_name
                            )));
                        }
                        if !written_regs.insert(reg_name.clone()) {
                            return Err(HwError::MultipleWriters(reg_name.clone()));
                        }
                    }
                    StageOp::WritePort { port_name, src } => {
                        Self::validate_signal_type(src)?;
                        if !out_ports.contains(port_name.as_str()) {
                            return Err(HwError::PortNotFound(port_name.clone()));
                        }
                        if !written_ports.insert(port_name.clone()) {
                            return Err(HwError::MultipleWriters(port_name.clone()));
                        }
                    }
                    StageOp::ComputeAlu(alu_name) => {
                        if !alu_names.contains(alu_name.as_str()) {
                            return Err(HwError::StructuralHazard(format!(
                                "Stage '{}' references undefined ALU '{}'",
                                stage.name, alu_name
                            )));
                        }
                    }
                }
            }
        }

        // 4. Combinational Acyclicity Check
        self.check_combinational_cycles()?;

        // 5. II = 1 Pipeline Hazard Verification
        for (i, stage) in self.stages.iter().enumerate() {
            if stage.stage_idx != i {
                return Err(HwError::StructuralHazard(format!(
                    "Stage {} index out of sequence, violating II=1 schedule",
                    stage.name
                )));
            }
        }

        Ok(())
    }

    fn check_combinational_cycles(&self) -> Result<(), HwError> {
        let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
        for alu in &self.alus {
            let deps = adj.entry(&alu.name).or_default();
            for inp in &alu.inputs {
                if let Signal::AluOut(other_alu) = inp {
                    deps.push(other_alu.as_str());
                }
            }
        }

        let mut visited = HashSet::new();
        let mut rec_stack = HashSet::new();

        for alu in &self.alus {
            if !visited.contains(alu.name.as_str())
                && Self::is_cyclic(alu.name.as_str(), &adj, &mut visited, &mut rec_stack)
            {
                return Err(HwError::CombinationalLoop(alu.name.clone()));
            }
        }
        Ok(())
    }

    fn is_cyclic<'a>(
        node: &'a str,
        adj: &HashMap<&'a str, Vec<&'a str>>,
        visited: &mut HashSet<&'a str>,
        rec_stack: &mut HashSet<&'a str>,
    ) -> bool {
        visited.insert(node);
        rec_stack.insert(node);

        if let Some(neighbors) = adj.get(node) {
            for &next in neighbors {
                if !visited.contains(next) {
                    if Self::is_cyclic(next, adj, visited, rec_stack) {
                        return true;
                    }
                } else if rec_stack.contains(next) {
                    return true;
                }
            }
        }

        rec_stack.remove(node);
        false
    }

    /// Emits valid Calyx `.futil` intermediate representation.
    pub fn emit_calyx(&self) -> Result<String, HwError> {
        self.validate()?;
        let mut out = String::new();

        out.push_str("import \"primitives/core.futil\";\n");
        out.push_str("import \"primitives/binary_operators.futil\";\n\n");

        out.push_str(&format!("component {}(\n", self.name));

        // Ports
        let mut in_ports = Vec::new();
        let mut out_ports = Vec::new();

        in_ports.push("  clk: 1".to_string());
        in_ports.push("  @reset rst: 1".to_string());
        in_ports.push("  @go go: 1".to_string());

        for port in &self.ports {
            let p_str = format!("  {}: {}", port.name, port.ty.width());
            if port.direction == PortDirection::In
                && !matches!(port.ty, HwType::Clock | HwType::Reset)
            {
                in_ports.push(p_str);
            } else if port.direction == PortDirection::Out {
                out_ports.push(p_str);
            }
        }
        out_ports.push("  @done done: 1".to_string());

        out.push_str(&in_ports.join(",\n"));
        out.push_str("\n) -> (\n");
        out.push_str(&out_ports.join(",\n"));
        out.push_str("\n) {\n");

        // Cells
        out.push_str("  cells {\n");
        for reg in &self.registers {
            out.push_str(&format!(
                "    {} = std_reg({});\n",
                reg.name,
                reg.ty.width()
            ));
        }
        for alu in &self.alus {
            let signed = self.alu_is_signed(alu);
            let prim = match (alu.op, signed) {
                (AluOp::Add, true) => "std_sadd",
                (AluOp::Add, false) => "std_add",
                (AluOp::Sub, true) => "std_ssub",
                (AluOp::Sub, false) => "std_sub",
                (AluOp::Mul, true) => "std_smult",
                (AluOp::Mul, false) => "std_mult",
                (AluOp::BitXor, _) => "std_xor",
                (AluOp::BitAnd, _) => "std_and",
                (AluOp::BitOr, _) => "std_or",
                (AluOp::Shl, _) => "std_lsh",
                (AluOp::Shr, true) => "std_srsh",
                (AluOp::Shr, false) => "std_rsh",
                (AluOp::Eq, _) => "std_eq",
                (AluOp::Lt, true) => "std_slt",
                (AluOp::Lt, false) => "std_lt",
                (AluOp::Mux, _) => "std_mux",
            };
            let cell_width = if matches!(alu.op, AluOp::Eq | AluOp::Lt)
                && matches!(alu.out_ty, HwType::Bool)
            {
                alu.inputs
                    .first()
                    .and_then(|s| self.signal_type(s))
                    .map(|t| t.width())
                    .unwrap_or(alu.out_ty.width())
            } else {
                alu.out_ty.width()
            };
            out.push_str(&format!("    {} = {}({});\n", alu.name, prim, cell_width));
        }
        out.push_str("  }\n\n");

        // Wires
        out.push_str("  wires {\n");
        for stage in &self.stages {
            out.push_str(&format!("    group {} {{\n", stage.name));
            let mut stage_regs: Vec<&str> = Vec::new();

            for op in &stage.operations {
                match op {
                    StageOp::ComputeAlu(alu_name) => {
                        let alu = self
                            .alus
                            .iter()
                            .find(|a| &a.name == alu_name)
                            .ok_or_else(|| {
                                HwError::StructuralHazard(format!(
                                    "Stage '{}' references undefined ALU '{}'",
                                    stage.name, alu_name
                                ))
                            })?;
                        if alu.op == AluOp::Mux {
                            out.push_str(&format!(
                                "      {}.cond = {};\n",
                                alu.name,
                                self.format_calyx_sig(&alu.inputs[0])
                            ));
                            out.push_str(&format!(
                                "      {}.tru = {};\n",
                                alu.name,
                                self.format_calyx_sig(&alu.inputs[1])
                            ));
                            out.push_str(&format!(
                                "      {}.fal = {};\n",
                                alu.name,
                                self.format_calyx_sig(&alu.inputs[2])
                            ));
                        } else {
                            out.push_str(&format!(
                                "      {}.left = {};\n",
                                alu.name,
                                self.format_calyx_sig(&alu.inputs[0])
                            ));
                            out.push_str(&format!(
                                "      {}.right = {};\n",
                                alu.name,
                                self.format_calyx_sig(&alu.inputs[1])
                            ));
                        }
                    }
                    StageOp::WriteReg { reg_name, src } => {
                        out.push_str(&format!(
                            "      {reg_name}.in = {};\n",
                            self.format_calyx_sig(src)
                        ));
                        out.push_str(&format!("      {reg_name}.write_en = 1'd1;\n"));
                        stage_regs.push(reg_name.as_str());
                    }
                    StageOp::WritePort { port_name, src } => {
                        out.push_str(&format!(
                            "      {port_name} = {};\n",
                            self.format_calyx_sig(src)
                        ));
                    }
                }
            }

            // Emit strictly ONE `[done]` signal per group
            match stage_regs.as_slice() {
                [] => {
                    out.push_str(&format!("      {}[done] = 1'd1;\n", stage.name));
                }
                [single_reg] => {
                    out.push_str(&format!(
                        "      {}[done] = {single_reg}.done;\n",
                        stage.name
                    ));
                }
                many_regs => {
                    let guard = many_regs
                        .iter()
                        .map(|r| format!("{r}.done"))
                        .collect::<Vec<_>>()
                        .join(" & ");
                    out.push_str(&format!("      {}[done] = ({guard}) ? 1'd1;\n", stage.name));
                }
            }
            out.push_str("    }\n");
        }
        out.push_str("  }\n\n");

        // Control
        out.push_str("  control {\n");
        out.push_str("    seq {\n");
        for stage in &self.stages {
            out.push_str(&format!("      {};\n", stage.name));
        }
        out.push_str("    }\n");
        out.push_str("  }\n");
        out.push_str("}\n");

        Ok(out)
    }

    fn format_calyx_sig(&self, sig: &Signal) -> String {
        match sig {
            Signal::Port(p) => p.clone(),
            Signal::RegOut(r) => format!("{r}.out"),
            Signal::AluOut(a) => format!("{a}.out"),
            Signal::Const(v, ty) => {
                let w = ty.width();
                format!("{w}'d{}", zero_extend_bits(*v, w))
            }
        }
    }

    /// Emits synthesizable IEEE 1800-2012 SystemVerilog `.sv`.
    pub fn emit_systemverilog(&self) -> Result<String, HwError> {
        self.validate()?;
        let mut out = String::new();

        out.push_str("// Generated by AXIOM hw.spatial compiler (IEEE 1800-2012)\n");
        out.push_str(&format!("module {} (\n", self.name));

        // Module Ports
        let mut port_lines = Vec::new();
        for port in &self.ports {
            let dir = match port.direction {
                PortDirection::In => "input ",
                PortDirection::Out => "output",
            };
            let type_str = match port.ty {
                HwType::Clock => "logic       ".to_string(),
                HwType::Reset => "logic       ".to_string(),
                HwType::Bool => "logic       ".to_string(),
                HwType::Bits(w) => format!("logic [{}:0] ", w - 1),
                HwType::SignedBits(w) => format!("logic signed [{}:0] ", w - 1),
            };
            port_lines.push(format!("  {} {}{}", dir, type_str, port.name));
        }
        out.push_str(&port_lines.join(",\n"));
        out.push_str("\n);\n\n");

        // Register Declarations
        out.push_str("  // Pipeline Registers\n");
        for reg in &self.registers {
            let signed_str = if reg.ty.is_signed() { " signed" } else { "" };
            out.push_str(&format!(
                "  logic{} [{}:0] {};\n",
                signed_str,
                reg.ty.width() - 1,
                reg.name
            ));
        }
        out.push('\n');

        // ALU Declarations
        out.push_str("  // Combinational ALU Signals\n");
        for alu in &self.alus {
            let signed_str = if alu.out_ty.is_signed() {
                " signed"
            } else {
                ""
            };
            out.push_str(&format!(
                "  logic{} [{}:0] {}_out;\n",
                signed_str,
                alu.out_ty.width() - 1,
                alu.name
            ));
        }
        out.push('\n');

        // Continuous Combinational Assignments
        out.push_str("  // Combinational Datapath\n");
        for alu in &self.alus {
            let signed = self.alu_is_signed(alu);
            let expr = match alu.op {
                AluOp::Add => format!(
                    "{} + {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::Sub => format!(
                    "{} - {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::Mul => format!(
                    "{} * {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::BitXor => format!(
                    "{} ^ {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::BitAnd => format!(
                    "{} & {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::BitOr => format!(
                    "{} | {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::Shl => format!(
                    "{} << {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::Shr => {
                    let shift_op = if signed { ">>>" } else { ">>" };
                    format!(
                        "{} {shift_op} {}",
                        self.format_sv_sig(&alu.inputs[0]),
                        self.format_sv_sig(&alu.inputs[1])
                    )
                }
                AluOp::Mux => format!(
                    "{} ? {} : {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1]),
                    self.format_sv_sig(&alu.inputs[2])
                ),
                AluOp::Eq => format!(
                    "{} == {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
                AluOp::Lt => format!(
                    "{} < {}",
                    self.format_sv_sig(&alu.inputs[0]),
                    self.format_sv_sig(&alu.inputs[1])
                ),
            };
            out.push_str(&format!("  assign {}_out = {expr};\n", alu.name));
        }
        out.push('\n');

        // Synchronous Clock / Reset Block
        if !self.registers.is_empty() {
            let clk = &self.registers[0].clk_port;
            let rst = &self.registers[0].rst_port;

            out.push_str(&format!(
                "  // Synchronous Register Transfer (always_ff @(posedge {clk}))\n"
            ));
            out.push_str(&format!("  always_ff @(posedge {clk}) begin\n"));
            out.push_str(&format!("    if ({rst}) begin\n"));
            for reg in &self.registers {
                let lit = Self::format_sv_const(reg.reset_val, reg.ty);
                out.push_str(&format!("      {} <= {lit};\n", reg.name));
            }
            out.push_str("    end else begin\n");
            for reg in &self.registers {
                out.push_str(&format!(
                    "      {} <= {};\n",
                    reg.name,
                    self.format_sv_sig(&reg.next_d)
                ));
            }
            out.push_str("    end\n");
            out.push_str("  end\n\n");
        }

        // Output Port Assignments driven by StageOp::WritePort
        let mut has_port_writes = false;
        for stage in &self.stages {
            for op in &stage.operations {
                if let StageOp::WritePort { port_name, src } = op {
                    if !has_port_writes {
                        out.push_str("  // Output Port Drivers\n");
                        has_port_writes = true;
                    }
                    out.push_str(&format!(
                        "  assign {port_name} = {};\n",
                        self.format_sv_sig(src)
                    ));
                }
            }
        }
        if has_port_writes {
            out.push('\n');
        }

        out.push_str("endmodule\n");
        Ok(out)
    }

    fn format_sv_sig(&self, sig: &Signal) -> String {
        match sig {
            Signal::Port(p) => p.clone(),
            Signal::RegOut(r) => r.clone(),
            Signal::AluOut(a) => format!("{a}_out"),
            Signal::Const(v, ty) => Self::format_sv_const(*v, *ty),
        }
    }
}

/// Pure Safe-Rust Cycle-Accurate RTL Simulator.
pub struct RtlSimulator {
    circuit: SpatialCircuit,
    reg_state: HashMap<String, i64>,
    alu_state: HashMap<String, i64>,
    elapsed_cycles: u64,
}

impl RtlSimulator {
    pub fn new(circuit: SpatialCircuit) -> Result<Self, HwError> {
        circuit.validate()?;
        let mut reg_state = HashMap::new();
        for reg in &circuit.registers {
            reg_state.insert(reg.name.clone(), normalize_hw_value(reg.reset_val, reg.ty));
        }

        Ok(Self {
            circuit,
            reg_state,
            alu_state: HashMap::new(),
            elapsed_cycles: 0,
        })
    }

    /// Evaluates one clock cycle edge.
    /// `inputs`: Mapping of input port names to values (including "rst" -> 0 or 1).
    pub fn step(&mut self, inputs: &HashMap<String, i64>) -> Result<HashMap<String, i64>, HwError> {
        // 1. Evaluate Combinational ALUs in stage topological order
        for stage in &self.circuit.stages {
            for op in &stage.operations {
                if let StageOp::ComputeAlu(alu_name) = op {
                    let alu = self
                        .circuit
                        .alus
                        .iter()
                        .find(|a| &a.name == alu_name)
                        .ok_or_else(|| {
                            HwError::StructuralHazard(format!(
                                "Stage '{}' references undefined ALU '{}'",
                                stage.name, alu_name
                            ))
                        })?;
                    let val = self.eval_alu(alu, inputs)?;
                    self.alu_state.insert(alu.name.clone(), val);
                }
            }
        }

        // 2. Sample Register Next Values
        let rst_val = *inputs.get("rst").unwrap_or(&0);
        let mut next_regs = HashMap::new();

        if rst_val != 0 {
            // Synchronous Reset: force reset_val
            for reg in &self.circuit.registers {
                next_regs.insert(reg.name.clone(), normalize_hw_value(reg.reset_val, reg.ty));
            }
        } else {
            // Latch next_d signal
            for reg in &self.circuit.registers {
                let sampled_val = self.eval_sig(&reg.next_d, inputs)?;
                next_regs.insert(reg.name.clone(), normalize_hw_value(sampled_val, reg.ty));
            }
        }

        // 3. Commit Register State on posedge clk
        self.reg_state = next_regs;
        self.elapsed_cycles += 1;

        // 4. Re-evaluate combinational ALUs driven by updated register outputs for Mealy/Moore port reads
        for stage in &self.circuit.stages {
            for op in &stage.operations {
                if let StageOp::ComputeAlu(alu_name) = op {
                    let alu = self
                        .circuit
                        .alus
                        .iter()
                        .find(|a| &a.name == alu_name)
                        .ok_or_else(|| {
                            HwError::StructuralHazard(format!(
                                "Stage '{}' references undefined ALU '{}'",
                                stage.name, alu_name
                            ))
                        })?;
                    let val = self.eval_alu(alu, inputs)?;
                    self.alu_state.insert(alu.name.clone(), val);
                }
            }
        }

        // 5. Collect Output Ports
        let mut outputs = HashMap::new();
        for port in &self.circuit.ports {
            if port.direction == PortDirection::Out {
                for stage in &self.circuit.stages {
                    for op in &stage.operations {
                        if let StageOp::WritePort { port_name, src } = op {
                            if port_name == &port.name {
                                let raw = self.eval_sig(src, inputs)?;
                                outputs.insert(port.name.clone(), normalize_hw_value(raw, port.ty));
                            }
                        }
                    }
                }
            }
        }

        Ok(outputs)
    }

    fn eval_sig(&self, sig: &Signal, inputs: &HashMap<String, i64>) -> Result<i64, HwError> {
        match sig {
            Signal::Port(p) => {
                let raw = inputs
                    .get(p)
                    .copied()
                    .ok_or_else(|| HwError::PortNotFound(p.clone()))?;
                if let Some(ty) = self.circuit.signal_type(sig) {
                    Ok(normalize_hw_value(raw, ty))
                } else {
                    Ok(raw)
                }
            }
            Signal::RegOut(r) => Ok(*self.reg_state.get(r).unwrap_or(&0)),
            Signal::AluOut(a) => Ok(*self.alu_state.get(a).unwrap_or(&0)),
            Signal::Const(v, ty) => Ok(normalize_hw_value(*v, *ty)),
        }
    }

    fn eval_alu(&self, alu: &HwAlu, inputs: &HashMap<String, i64>) -> Result<i64, HwError> {
        let in0_raw = self.eval_sig(&alu.inputs[0], inputs)?;
        let in1_raw = if alu.inputs.len() > 1 {
            self.eval_sig(&alu.inputs[1], inputs)?
        } else {
            0
        };

        let ty0 = self
            .circuit
            .signal_type(&alu.inputs[0])
            .unwrap_or(alu.out_ty);
        let ty1 = alu
            .inputs
            .get(1)
            .and_then(|s| self.circuit.signal_type(s))
            .unwrap_or(alu.out_ty);
        let op_signed = self.circuit.alu_is_signed(alu);

        let res = match alu.op {
            AluOp::Add => in0_raw.wrapping_add(in1_raw),
            AluOp::Sub => in0_raw.wrapping_sub(in1_raw),
            AluOp::Mul => in0_raw.wrapping_mul(in1_raw),
            AluOp::BitXor => in0_raw ^ in1_raw,
            AluOp::BitAnd => in0_raw & in1_raw,
            AluOp::BitOr => in0_raw | in1_raw,
            AluOp::Shl => {
                let shamt = zero_extend_bits(in1_raw, ty1.width());
                if shamt >= 64 {
                    0
                } else {
                    (in0_raw as u64).wrapping_shl(shamt as u32) as i64
                }
            }
            AluOp::Shr => {
                let shamt = zero_extend_bits(in1_raw, ty1.width());
                if op_signed {
                    let s0 = sign_extend_bits(in0_raw, ty0.width());
                    if shamt >= 64 {
                        if s0 < 0 { -1 } else { 0 }
                    } else {
                        s0 >> (shamt as u32)
                    }
                } else {
                    let u0 = zero_extend_bits(in0_raw, ty0.width());
                    if shamt >= 64 {
                        0
                    } else {
                        (u0 >> (shamt as u32)) as i64
                    }
                }
            }
            AluOp::Mux => {
                let cond = in0_raw;
                let true_val = in1_raw;
                let false_val = self.eval_sig(&alu.inputs[2], inputs)?;
                if cond != 0 {
                    true_val
                } else {
                    false_val
                }
            }
            AluOp::Eq => {
                if op_signed {
                    (sign_extend_bits(in0_raw, ty0.width())
                        == sign_extend_bits(in1_raw, ty1.width())) as i64
                } else {
                    (zero_extend_bits(in0_raw, ty0.width())
                        == zero_extend_bits(in1_raw, ty1.width())) as i64
                }
            }
            AluOp::Lt => {
                if op_signed {
                    (sign_extend_bits(in0_raw, ty0.width())
                        < sign_extend_bits(in1_raw, ty1.width())) as i64
                } else {
                    (zero_extend_bits(in0_raw, ty0.width())
                        < zero_extend_bits(in1_raw, ty1.width())) as i64
                }
            }
        };

        Ok(normalize_hw_value(res, alu.out_ty))
    }

    pub fn get_reg(&self, name: &str) -> Option<i64> {
        self.reg_state.get(name).copied()
    }

    pub fn cycles(&self) -> u64 {
        self.elapsed_cycles
    }
}
