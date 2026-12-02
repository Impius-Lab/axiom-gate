#![forbid(unsafe_code)]

use axiom_codec::diagnostic::SourceSpan;
use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_codec::wire::sexpr::{format_expr_sexpr, parse_sexpr_tokens, SExpr};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

pub const SMT_COUNTEREXAMPLE_SCHEMA: &str =
    "https://axiom-lang.org/spec/v0.1/smt_counterexample.json";

/// Sign-extends an unsigned `bits`-wide bitvector value to `i64`.
#[inline]
pub fn sign_extend_bv(val: u64, bits: u32) -> i64 {
    if bits == 0 || bits >= 64 {
        val as i64
    } else {
        let shift = 64 - bits;
        ((val << shift) as i64) >> shift
    }
}

#[inline]
pub(crate) fn coerce_bv_to_param_type(raw_bits: u64, ty: &str) -> ConcreteVal {
    match ty.trim() {
        "u8" => ConcreteVal::U64(raw_bits & 0xFF),
        "u16" => ConcreteVal::U64(raw_bits & 0xFFFF),
        "u32" => ConcreteVal::U64(raw_bits & 0xFFFF_FFFF),
        "u64" | "usize" => ConcreteVal::U64(raw_bits),
        "f32" => ConcreteVal::Float(f32::from_bits(raw_bits as u32) as f64),
        "f64" => ConcreteVal::Float(f64::from_bits(raw_bits)),
        "i8" => ConcreteVal::I64(sign_extend_bv(raw_bits, 8)),
        "i16" => ConcreteVal::I64(sign_extend_bv(raw_bits, 16)),
        "i32" => ConcreteVal::I64(sign_extend_bv(raw_bits, 32)),
        "i64" | "isize" => ConcreteVal::I64(raw_bits as i64),
        "unit" => ConcreteVal::Unit,
        _ => ConcreteVal::I64(raw_bits as i64),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CounterexampleError {
    ModelParseError(String),
    MissingVariable(String),
    EvaluationError(String),
    SerializationError(String),
    NoViolatedClause,
}

impl fmt::Display for CounterexampleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ModelParseError(msg) => write!(f, "Z3 model parse error: {msg}"),
            Self::MissingVariable(var) => write!(f, "Missing variable in model: {var}"),
            Self::EvaluationError(msg) => write!(f, "Evaluation error: {msg}"),
            Self::SerializationError(msg) => write!(f, "JSON serialization error: {msg}"),
            Self::NoViolatedClause => write!(f, "No contract clause violated on given inputs"),
        }
    }
}

impl std::error::Error for CounterexampleError {}

const CANON_F64_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

#[inline]
fn canonical_f64_bits(v: f64) -> u64 {
    if v.is_nan() {
        CANON_F64_NAN_BITS
    } else {
        v.to_bits()
    }
}

#[derive(Debug, Clone)]
pub enum ConcreteVal {
    I64(i64),
    U64(u64),
    Float(f64),
    Bool(bool),
    String(String),
    Unit,
}

impl ConcreteVal {
    #[inline]
    fn variant_rank(&self) -> u8 {
        match self {
            Self::I64(_) => 0,
            Self::U64(_) => 1,
            Self::Float(_) => 2,
            Self::Bool(_) => 3,
            Self::String(_) => 4,
            Self::Unit => 5,
        }
    }
}

impl PartialEq for ConcreteVal {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::I64(a), Self::I64(b)) => a == b,
            (Self::U64(a), Self::U64(b)) => a == b,
            (Self::Float(a), Self::Float(b)) => canonical_f64_bits(*a) == canonical_f64_bits(*b),
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::String(a), Self::String(b)) => a == b,
            (Self::Unit, Self::Unit) => true,
            _ => false,
        }
    }
}

impl Eq for ConcreteVal {}

impl PartialOrd for ConcreteVal {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ConcreteVal {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Self::I64(a), Self::I64(b)) => a.cmp(b),
            (Self::U64(a), Self::U64(b)) => a.cmp(b),
            (Self::Float(a), Self::Float(b)) => {
                let ca = f64::from_bits(canonical_f64_bits(*a));
                let cb = f64::from_bits(canonical_f64_bits(*b));
                ca.total_cmp(&cb)
            }
            (Self::Bool(a), Self::Bool(b)) => a.cmp(b),
            (Self::String(a), Self::String(b)) => a.cmp(b),
            (Self::Unit, Self::Unit) => std::cmp::Ordering::Equal,
            _ => self.variant_rank().cmp(&other.variant_rank()),
        }
    }
}

impl std::hash::Hash for ConcreteVal {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.variant_rank().hash(state);
        match self {
            Self::I64(n) => n.hash(state),
            Self::U64(n) => n.hash(state),
            Self::Float(v) => canonical_f64_bits(*v).hash(state),
            Self::Bool(b) => b.hash(state),
            Self::String(s) => s.hash(state),
            Self::Unit => {}
        }
    }
}

impl Serialize for ConcreteVal {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::I64(n) => serializer.serialize_i64(*n),
            Self::U64(n) => serializer.serialize_u64(*n),
            Self::Float(v) => {
                if v.is_nan() {
                    serializer.serialize_str("NaN")
                } else if *v == f64::INFINITY {
                    serializer.serialize_str("Infinity")
                } else if *v == f64::NEG_INFINITY {
                    serializer.serialize_str("-Infinity")
                } else {
                    serializer.serialize_f64(*v)
                }
            }
            Self::Bool(b) => serializer.serialize_bool(*b),
            Self::String(s) => serializer.serialize_str(s),
            Self::Unit => serializer.serialize_unit(),
        }
    }
}

impl<'de> Deserialize<'de> for ConcreteVal {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct ConcreteValVisitor;

        impl<'de> serde::de::Visitor<'de> for ConcreteValVisitor {
            type Value = ConcreteVal;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an integer, float, boolean, string, or null")
            }

            fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<Self::Value, E> {
                Ok(ConcreteVal::I64(v))
            }

            fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<Self::Value, E> {
                if let Ok(i) = i64::try_from(v) {
                    Ok(ConcreteVal::I64(i))
                } else {
                    Ok(ConcreteVal::U64(v))
                }
            }

            fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Self::Value, E> {
                Ok(ConcreteVal::Float(v))
            }

            fn visit_bool<E: serde::de::Error>(self, v: bool) -> Result<Self::Value, E> {
                Ok(ConcreteVal::Bool(v))
            }

            fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
                match v {
                    "NaN" => Ok(ConcreteVal::Float(f64::NAN)),
                    "Infinity" | "+Infinity" => Ok(ConcreteVal::Float(f64::INFINITY)),
                    "-Infinity" => Ok(ConcreteVal::Float(f64::NEG_INFINITY)),
                    _ => Ok(ConcreteVal::String(v.to_owned())),
                }
            }

            fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
                match v.as_str() {
                    "NaN" => Ok(ConcreteVal::Float(f64::NAN)),
                    "Infinity" | "+Infinity" => Ok(ConcreteVal::Float(f64::INFINITY)),
                    "-Infinity" => Ok(ConcreteVal::Float(f64::NEG_INFINITY)),
                    _ => Ok(ConcreteVal::String(v)),
                }
            }

            fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
                Ok(ConcreteVal::Unit)
            }

            fn visit_none<E: serde::de::Error>(self) -> Result<Self::Value, E> {
                Ok(ConcreteVal::Unit)
            }
        }

        deserializer.deserialize_any(ConcreteValVisitor)
    }
}

impl fmt::Display for ConcreteVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::I64(n) => write!(f, "{n}"),
            Self::U64(n) => write!(f, "{n}"),
            Self::Float(v) => {
                if v.is_nan() {
                    write!(f, "NaN")
                } else if *v == f64::INFINITY {
                    write!(f, "+oo")
                } else if *v == f64::NEG_INFINITY {
                    write!(f, "-oo")
                } else {
                    write!(f, "{v:?}")
                }
            }
            Self::Bool(b) => write!(f, "{b}"),
            Self::String(s) => write!(f, "\"{s}\""),
            Self::Unit => write!(f, "()"),
        }
    }
}

impl ConcreteVal {
    #[inline]
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::I64(n) => Some(*n),
            Self::U64(n) => Some(*n as i64),
            _ => None,
        }
    }

    #[inline]
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::U64(n) => Some(*n),
            Self::I64(n) => Some(*n as u64),
            _ => None,
        }
    }

    #[inline]
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Self::Float(v) => Some(*v),
            Self::I64(n) => Some(*n as f64),
            Self::U64(n) => Some(*n as f64),
            _ => None,
        }
    }

    #[inline]
    pub fn is_float(&self) -> bool {
        matches!(self, Self::Float(_))
    }

    #[inline]
    pub fn is_integer(&self) -> bool {
        matches!(self, Self::I64(_) | Self::U64(_))
    }

    /// Total ordering comparison supporting mixed (I64, U64) and (U64, I64)
    pub fn cmp_val(&self, other: &Self) -> Option<std::cmp::Ordering> {
        match (self, other) {
            (Self::I64(a), Self::I64(b)) => Some(a.cmp(b)),
            (Self::U64(a), Self::U64(b)) => Some(a.cmp(b)),
            (Self::I64(a), Self::U64(b)) => {
                if *a < 0 {
                    Some(std::cmp::Ordering::Less)
                } else {
                    Some((*a as u64).cmp(b))
                }
            }
            (Self::U64(a), Self::I64(b)) => {
                if *b < 0 {
                    Some(std::cmp::Ordering::Greater)
                } else {
                    Some(a.cmp(&(*b as u64)))
                }
            }
            (Self::Bool(a), Self::Bool(b)) => Some(a.cmp(b)),
            (Self::String(a), Self::String(b)) => Some(a.cmp(b)),
            (Self::Unit, Self::Unit) => Some(std::cmp::Ordering::Equal),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExecutionStep {
    pub step_index: usize,
    pub expression: String,
    pub state: BTreeMap<String, ConcreteVal>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CounterexampleModel {
    pub inputs: BTreeMap<String, ConcreteVal>,
    pub evaluated_return: ConcreteVal,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub branch_trace: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub execution_trace: Vec<ExecutionStep>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub evaluated_values: BTreeMap<String, ConcreteVal>,
    pub predicate_truth: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SmtCounterexample {
    #[serde(rename = "$schema")]
    pub schema: String,
    pub status: String,
    pub error_code: String,
    pub function_name: String,
    pub violated_clause_index: usize,
    pub violated_clause: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_span: Option<SourceSpan>,
    pub counterexample_model: CounterexampleModel,
    pub actionable_guidance: String,
}

impl SmtCounterexample {
    pub fn to_json_string(&self) -> Result<String, CounterexampleError> {
        serde_json::to_string_pretty(self)
            .map_err(|e| CounterexampleError::SerializationError(e.to_string()))
    }
}

pub fn parse_z3_model(
    raw_output: &str,
) -> Result<BTreeMap<String, ConcreteVal>, CounterexampleError> {
    let trimmed = raw_output.trim();
    let body = if let Some(stripped) = trimmed.strip_prefix("sat") {
        stripped.trim()
    } else {
        trimmed
    };

    if body.is_empty() {
        return Ok(BTreeMap::new());
    }

    let sexprs =
        parse_sexpr_tokens(body).map_err(|e| CounterexampleError::ModelParseError(e.message))?;

    let mut model_map = BTreeMap::new();
    let outer_list = match sexprs.into_iter().next() {
        Some(SExpr::List(list, _)) => list,
        _ => {
            return Err(CounterexampleError::ModelParseError(
                "Expected outer S-expression list in model".into(),
            ))
        }
    };

    for entry in outer_list {
        if let SExpr::List(items, _) = entry {
            if items.len() >= 5 {
                if let SExpr::Atom(head, _) = &items[0] {
                    if head == "define-fun" {
                        if let SExpr::List(params, _) = &items[2] {
                            if !params.is_empty() {
                                continue;
                            }
                        }
                        if let SExpr::Atom(name, _) = &items[1] {
                            let val = parse_sexpr_val(&items[4])?;
                            model_map.insert(name.clone(), val);
                        }
                    }
                }
            }
        }
    }

    Ok(model_map)
}

fn parse_bv_sexpr_with_width(sexpr: &SExpr) -> Option<(u64, u32)> {
    match sexpr {
        SExpr::Atom(s, _) => {
            if let Some(bin_part) = s.strip_prefix("#b") {
                let val = u64::from_str_radix(bin_part, 2).ok()?;
                Some((val, bin_part.len() as u32))
            } else if let Some(hex_part) = s.strip_prefix("#x") {
                let val = u64::from_str_radix(hex_part, 16).ok()?;
                Some((val, (hex_part.len() * 4) as u32))
            } else {
                None
            }
        }
        SExpr::List(items, _) if items.len() == 3 => {
            if let (SExpr::Atom(u, _), SExpr::Atom(bv_tok, _), SExpr::Atom(w_tok, _)) =
                (&items[0], &items[1], &items[2])
            {
                if u == "_" {
                    let val = bv_tok.strip_prefix("bv")?.parse::<u64>().ok()?;
                    let width = w_tok.parse::<u32>().ok()?;
                    return Some((val, width));
                }
            }
            None
        }
        _ => None,
    }
}

/// Parses an SMT-LIB2 `FloatingPoint` value S-expression (`(_ +zero ...)`, `(_ -zero ...)`,
/// `(_ +oo ...)`, `(_ -oo ...)`, `(_ NaN ...)`, `(fp #b... #x/#b... #x/#b...)`, or `((_ to_fp ...) ...)`)
/// into an `f64`.
pub fn parse_fp_sexpr_to_f64(sexpr: &SExpr) -> Option<f64> {
    let SExpr::List(items, _) = sexpr else {
        return None;
    };
    if items.len() == 4 {
        if let SExpr::Atom(head, _) = &items[0] {
            if head == "_" {
                if let SExpr::Atom(kind, _) = &items[1] {
                    return match kind.as_str() {
                        "+zero" => Some(0.0_f64),
                        "-zero" => Some(-0.0_f64),
                        "+oo" => Some(f64::INFINITY),
                        "-oo" => Some(f64::NEG_INFINITY),
                        "NaN" => Some(f64::NAN),
                        _ => None,
                    };
                }
            } else if head == "fp" {
                let (sign, _sw) = parse_bv_sexpr_with_width(&items[1])?;
                let (exp, ew) = parse_bv_sexpr_with_width(&items[2])?;
                let (sig, mw) = parse_bv_sexpr_with_width(&items[3])?;
                if ew == 11 && mw == 52 {
                    let bits =
                        ((sign & 1) << 63) | ((exp & 0x7FF) << 52) | (sig & 0x000F_FFFF_FFFF_FFFF);
                    return Some(f64::from_bits(bits));
                } else if ew == 8 && mw == 23 {
                    let bits32 = (((sign as u32) & 1) << 31)
                        | (((exp as u32) & 0xFF) << 23)
                        | ((sig as u32) & 0x007F_FFFF);
                    return Some(f32::from_bits(bits32) as f64);
                }
            }
        }
    } else if items.len() == 2 {
        // ((_ to_fp 11 53) #x...) or ((_ to_fp 8 24) #x...)
        if let SExpr::List(op_items, _) = &items[0] {
            if op_items.len() == 4 {
                if let (
                    SExpr::Atom(u, _),
                    SExpr::Atom(op_name, _),
                    SExpr::Atom(eb_s, _),
                    SExpr::Atom(sb_s, _),
                ) = (&op_items[0], &op_items[1], &op_items[2], &op_items[3])
                {
                    if u == "_" && op_name == "to_fp" {
                        let (bv_val, _bw) = parse_bv_sexpr_with_width(&items[1])?;
                        if eb_s == "11" && sb_s == "53" {
                            return Some(f64::from_bits(bv_val));
                        } else if eb_s == "8" && sb_s == "24" {
                            return Some(f32::from_bits(bv_val as u32) as f64);
                        }
                    }
                }
            }
        }
    }
    None
}

fn parse_sexpr_val(sexpr: &SExpr) -> Result<ConcreteVal, CounterexampleError> {
    if let Some(f) = parse_fp_sexpr_to_f64(sexpr) {
        return Ok(ConcreteVal::Float(f));
    }
    match sexpr {
        SExpr::Atom(s, _) => {
            if let Some(hex_part) = s.strip_prefix("#x") {
                let u = u64::from_str_radix(hex_part, 16)
                    .map_err(|e| CounterexampleError::ModelParseError(e.to_string()))?;
                Ok(ConcreteVal::I64(u as i64))
            } else if let Some(bin_part) = s.strip_prefix("#b") {
                let u = u64::from_str_radix(bin_part, 2)
                    .map_err(|e| CounterexampleError::ModelParseError(e.to_string()))?;
                Ok(ConcreteVal::U64(u))
            } else if s == "true" {
                Ok(ConcreteVal::Bool(true))
            } else if s == "false" {
                Ok(ConcreteVal::Bool(false))
            } else if let Ok(n) = s.parse::<i64>() {
                Ok(ConcreteVal::I64(n))
            } else if let Ok(u) = s.parse::<u64>() {
                Ok(ConcreteVal::U64(u))
            } else if s.contains('.') {
                if let Ok(f) = s.parse::<f64>() {
                    return Ok(ConcreteVal::Float(f));
                }
                Ok(ConcreteVal::String(s.clone()))
            } else {
                Ok(ConcreteVal::String(s.clone()))
            }
        }
        SExpr::List(items, _) => {
            if items.len() == 2 {
                if let (SExpr::Atom(op, _), SExpr::Atom(num_str, _)) = (&items[0], &items[1]) {
                    if op == "-" {
                        if num_str.contains('.') {
                            if let Ok(f) = num_str.parse::<f64>() {
                                return Ok(ConcreteVal::Float(-f));
                            }
                        }
                        let mag: u128 = num_str
                            .parse()
                            .map_err(|e| CounterexampleError::ModelParseError(format!("{e}")))?;
                        if mag == (i64::MIN.unsigned_abs() as u128) {
                            return Ok(ConcreteVal::I64(i64::MIN));
                        } else if mag <= (i64::MAX as u128) {
                            return Ok(ConcreteVal::I64(-(mag as i64)));
                        }
                    } else if op == "fp.neg" {
                        if let Some(f) = parse_fp_sexpr_to_f64(&items[1]) {
                            return Ok(ConcreteVal::Float(-f));
                        }
                    }
                } else if let SExpr::Atom(op, _) = &items[0] {
                    if op == "fp.neg" {
                        if let Some(f) = parse_fp_sexpr_to_f64(&items[1]) {
                            return Ok(ConcreteVal::Float(-f));
                        }
                    }
                }
            } else if items.len() == 3 {
                if let (SExpr::Atom(u, _), SExpr::Atom(bv_tok, _), SExpr::Atom(_w_tok, _)) =
                    (&items[0], &items[1], &items[2])
                {
                    if u == "_" {
                        if let Some(num_str) = bv_tok.strip_prefix("bv") {
                            let val = num_str
                                .parse::<u64>()
                                .map_err(|e| CounterexampleError::ModelParseError(e.to_string()))?;
                            return Ok(ConcreteVal::U64(val));
                        }
                    }
                }
            }
            Err(CounterexampleError::ModelParseError(format!(
                "Unrecognized value expression: {sexpr:?}"
            )))
        }
        SExpr::StringLit(s, _) => Ok(ConcreteVal::String(s.clone())),
    }
}

enum EvalFlow {
    Val(ConcreteVal),
    Return(ConcreteVal),
}

impl EvalFlow {
    fn into_val(self) -> ConcreteVal {
        match self {
            Self::Val(v) | Self::Return(v) => v,
        }
    }
}

pub struct EvaluationRecord {
    pub return_val: ConcreteVal,
    pub branch_trace: Vec<String>,
    pub execution_trace: Vec<ExecutionStep>,
}

pub struct ConcreteEvaluator;

impl ConcreteEvaluator {
    pub fn evaluate(
        func: &WireFunc,
        inputs: &BTreeMap<String, ConcreteVal>,
    ) -> Result<EvaluationRecord, CounterexampleError> {
        let mut env = Vec::with_capacity(func.params.len() + 16);
        for i in 0..func.params.len() {
            let key_v = format!("v_{}", i + 1);
            let p_ty = func.params.get(i).map(|s| s.as_str()).unwrap_or("i64");
            let default_val = match p_ty.trim() {
                "u8" | "u16" | "u32" | "u64" | "usize" => ConcreteVal::U64(0),
                "f32" | "f64" => ConcreteVal::Float(0.0),
                "bool" => ConcreteVal::Bool(false),
                "unit" => ConcreteVal::Unit,
                _ => ConcreteVal::I64(0),
            };
            let raw_val = if let Some(v) = inputs.get(&key_v) {
                v.clone()
            } else if let Some(p_name) = func.params.get(i) {
                inputs.get(p_name).cloned().unwrap_or(default_val)
            } else {
                default_val
            };
            let prefix = format!("{key_v}__");
            let struct_fields: BTreeMap<String, ConcreteVal> = inputs
                .iter()
                .filter_map(|(k, val)| k.strip_prefix(&prefix).map(|f| (f.to_string(), val.clone())))
                .collect();
            if !struct_fields.is_empty() {
                if let Ok(json_s) = serde_json::to_string(&struct_fields) {
                    env.push(ConcreteVal::String(format!("__struct__:{json_s}")));
                    continue;
                }
            }
            let coerced = match raw_val {
                ConcreteVal::Float(v) if p_ty.trim() == "f32" => {
                    ConcreteVal::Float((v as f32) as f64)
                }
                ConcreteVal::Float(v) => ConcreteVal::Float(v),
                ConcreteVal::I64(n) => coerce_bv_to_param_type(n as u64, p_ty),
                ConcreteVal::U64(u) => coerce_bv_to_param_type(u, p_ty),
                other => other,
            };
            env.push(coerced);
        }

        let mut trace = Vec::new();
        let mut branch_trace = Vec::new();
        let mut gamma_counter = 0;

        let return_val = Self::eval_flow(
            &func.body,
            Some(func),
            0,
            &mut env,
            &mut trace,
            &mut branch_trace,
            &mut gamma_counter,
        )?
        .into_val();

        let ret_ty = func.ret_type.trim();
        let return_val = match return_val {
            ConcreteVal::Float(v) if ret_ty == "f32" => ConcreteVal::Float((v as f32) as f64),
            ConcreteVal::Float(v) => ConcreteVal::Float(v),
            ConcreteVal::I64(n) if ret_ty == "f64" => ConcreteVal::Float(n as f64),
            ConcreteVal::I64(n) if ret_ty == "f32" => ConcreteVal::Float((n as f32) as f64),
            ConcreteVal::U64(n) if ret_ty == "f64" => ConcreteVal::Float(n as f64),
            ConcreteVal::U64(n) if ret_ty == "f32" => ConcreteVal::Float((n as f32) as f64),
            ConcreteVal::I64(n) => coerce_bv_to_param_type(n as u64, ret_ty),
            ConcreteVal::U64(n) => coerce_bv_to_param_type(n, ret_ty),
            other => other,
        };

        Ok(EvaluationRecord {
            return_val,
            branch_trace,
            execution_trace: trace,
        })
    }

    pub fn eval_expr(
        expr: &WireExpr,
        env: &mut Vec<ConcreteVal>,
        trace: &mut Vec<ExecutionStep>,
        branch_trace: &mut Vec<String>,
        gamma_counter: &mut usize,
    ) -> Result<ConcreteVal, CounterexampleError> {
        Ok(Self::eval_flow(expr, None, 0, env, trace, branch_trace, gamma_counter)?.into_val())
    }

    fn eval_flow(
        expr: &WireExpr,
        self_func: Option<&WireFunc>,
        call_depth: usize,
        env: &mut Vec<ConcreteVal>,
        trace: &mut Vec<ExecutionStep>,
        branch_trace: &mut Vec<String>,
        gamma_counter: &mut usize,
    ) -> Result<EvalFlow, CounterexampleError> {
        if call_depth > 256 {
            return Err(CounterexampleError::EvaluationError(
                "Recursion depth limit exceeded in ConcreteEvaluator".into(),
            ));
        }
        macro_rules! step_val {
            ($e:expr) => {
                match Self::eval_flow(
                    $e,
                    self_func,
                    call_depth,
                    env,
                    trace,
                    branch_trace,
                    gamma_counter,
                )? {
                    EvalFlow::Val(v) => v,
                    ret @ EvalFlow::Return(_) => return Ok(ret),
                }
            };
        }

        match expr {
            WireExpr::Var(idx) => {
                let i = *idx as usize;
                if i < env.len() {
                    Ok(EvalFlow::Val(env[env.len() - 1 - i].clone()))
                } else {
                    Err(CounterexampleError::EvaluationError(format!(
                        "Unbound de Bruijn index {idx}"
                    )))
                }
            }
            WireExpr::FreeVar(name) => Err(CounterexampleError::EvaluationError(format!(
                "Unbound free variable {name}"
            ))),
            WireExpr::ConstI64(n) => Ok(EvalFlow::Val(ConcreteVal::I64(*n))),
            WireExpr::ConstU64(n) => Ok(EvalFlow::Val(ConcreteVal::U64(*n))),
            WireExpr::ConstF64(bits) => Ok(EvalFlow::Val(ConcreteVal::Float(f64::from_bits(*bits)))),
            WireExpr::ConstBool(b) => Ok(EvalFlow::Val(ConcreteVal::Bool(*b))),
            WireExpr::ConstUnit
            | WireExpr::Dup(_)
            | WireExpr::Drop(_)
            | WireExpr::DropReuse(_) => Ok(EvalFlow::Val(ConcreteVal::Unit)),
            WireExpr::StringLit(s) => Ok(EvalFlow::Val(ConcreteVal::String(s.clone()))),
            WireExpr::RegionScope(_, body) => {
                Self::eval_flow(body, self_func, call_depth, env, trace, branch_trace, gamma_counter)
            }
            WireExpr::Let(val_expr, body_expr) | WireExpr::LetMut(val_expr, body_expr) => {
                let v = step_val!(val_expr);
                let mut state = BTreeMap::new();
                state.insert("let_val".into(), v.clone());
                trace.push(ExecutionStep {
                    step_index: trace.len() + 1,
                    expression: format_expr_to_string(val_expr),
                    state,
                });
                env.push(v);
                let res = Self::eval_flow(
                    body_expr,
                    self_func,
                    call_depth,
                    env,
                    trace,
                    branch_trace,
                    gamma_counter,
                );
                env.pop();
                res
            }
            WireExpr::AssignMut(target, val_expr, body_expr) => {
                let v = step_val!(val_expr);
                let t_idx = *target as usize;
                if t_idx >= env.len() {
                    return Err(CounterexampleError::EvaluationError(format!(
                        "Unbound AssignMut index {target}"
                    )));
                }
                let pos = env.len() - 1 - t_idx;
                env[pos] = v;
                Self::eval_flow(
                    body_expr,
                    self_func,
                    call_depth,
                    env,
                    trace,
                    branch_trace,
                    gamma_counter,
                )
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                let c_val = step_val!(cond);
                let gid = *gamma_counter;
                *gamma_counter += 1;
                match c_val {
                    ConcreteVal::Bool(true) => {
                        let branch_name = format!("gamma_{gid}:then");
                        branch_trace.push(branch_name.clone());
                        let mut state = BTreeMap::new();
                        state.insert("branch".into(), ConcreteVal::String(branch_name));
                        trace.push(ExecutionStep {
                            step_index: trace.len() + 1,
                            expression: format_expr_to_string(cond),
                            state,
                        });
                        Self::eval_flow(
                            then_b,
                            self_func,
                            call_depth,
                            env,
                            trace,
                            branch_trace,
                            gamma_counter,
                        )
                    }
                    ConcreteVal::Bool(false) => {
                        let branch_name = format!("gamma_{gid}:else");
                        branch_trace.push(branch_name.clone());
                        let mut state = BTreeMap::new();
                        state.insert("branch".into(), ConcreteVal::String(branch_name));
                        trace.push(ExecutionStep {
                            step_index: trace.len() + 1,
                            expression: format_expr_to_string(cond),
                            state,
                        });
                        Self::eval_flow(
                            else_b,
                            self_func,
                            call_depth,
                            env,
                            trace,
                            branch_trace,
                            gamma_counter,
                        )
                    }
                    _ => Err(CounterexampleError::EvaluationError(
                        "Gamma condition not boolean".into(),
                    )),
                }
            }
            WireExpr::Add(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                Ok(EvalFlow::Val(eval_binop("+", lv, rv)?))
            }
            WireExpr::Sub(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                Ok(EvalFlow::Val(eval_binop("-", lv, rv)?))
            }
            WireExpr::Mul(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                Ok(EvalFlow::Val(eval_binop("*", lv, rv)?))
            }
            WireExpr::Le(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                Ok(EvalFlow::Val(eval_binop("<=", lv, rv)?))
            }
            WireExpr::Eq(l, r) => {
                let lv = step_val!(l);
                let rv = step_val!(r);
                Ok(EvalFlow::Val(eval_binop("==", lv, rv)?))
            }
            WireExpr::Binary(op, l, r) => {
                if op == "&&" || op == "and" {
                    let lv = step_val!(l);
                    return match lv {
                        ConcreteVal::Bool(false) => Ok(EvalFlow::Val(ConcreteVal::Bool(false))),
                        ConcreteVal::Bool(true) => {
                            let rv = step_val!(r);
                            eval_binop("&&", ConcreteVal::Bool(true), rv).map(EvalFlow::Val)
                        }
                        _ => Err(CounterexampleError::EvaluationError(
                            "Type mismatch in &&".into(),
                        )),
                    };
                }
                if op == "||" || op == "or" {
                    let lv = step_val!(l);
                    return match lv {
                        ConcreteVal::Bool(true) => Ok(EvalFlow::Val(ConcreteVal::Bool(true))),
                        ConcreteVal::Bool(false) => {
                            let rv = step_val!(r);
                            eval_binop("||", ConcreteVal::Bool(false), rv).map(EvalFlow::Val)
                        }
                        _ => Err(CounterexampleError::EvaluationError(
                            "Type mismatch in ||".into(),
                        )),
                    };
                }
                let lv = step_val!(l);
                let rv = step_val!(r);
                Ok(EvalFlow::Val(eval_binop(op, lv, rv)?))
            }
            WireExpr::Unary(op, e) => {
                let v = step_val!(e);
                match op.as_str() {
                    "-" => match v {
                        ConcreteVal::I64(n) => Ok(EvalFlow::Val(ConcreteVal::I64(n.wrapping_neg()))),
                        ConcreteVal::U64(n) => {
                            Ok(EvalFlow::Val(ConcreteVal::U64(n.wrapping_neg())))
                        }
                        ConcreteVal::Float(f) => Ok(EvalFlow::Val(ConcreteVal::Float(-f))),
                        _ => Err(CounterexampleError::EvaluationError(
                            "Unary - on non-numeric value".into(),
                        )),
                    },
                    "~" => match v {
                        ConcreteVal::I64(n) => Ok(EvalFlow::Val(ConcreteVal::I64(!n))),
                        ConcreteVal::U64(n) => Ok(EvalFlow::Val(ConcreteVal::U64(!n))),
                        _ => Err(CounterexampleError::EvaluationError(
                            "Unary ~ on non-integer".into(),
                        )),
                    },
                    "!" | "not" => match v {
                        ConcreteVal::Bool(b) => Ok(EvalFlow::Val(ConcreteVal::Bool(!b))),
                        ConcreteVal::I64(n) if op == "!" => Ok(EvalFlow::Val(ConcreteVal::I64(!n))),
                        ConcreteVal::U64(n) if op == "!" => Ok(EvalFlow::Val(ConcreteVal::U64(!n))),
                        _ => Err(CounterexampleError::EvaluationError(
                            "Unary ! on unsupported value".into(),
                        )),
                    },
                    _ => Err(CounterexampleError::EvaluationError(format!(
                        "Unsupported unary op {op}"
                    ))),
                }
            }
            WireExpr::Ret(e) => {
                let v = step_val!(e);
                Ok(EvalFlow::Return(v))
            }
            WireExpr::Block(stmts) => {
                let mut last = ConcreteVal::Unit;
                for s in stmts {
                    match Self::eval_flow(
                        s,
                        self_func,
                        call_depth,
                        env,
                        trace,
                        branch_trace,
                        gamma_counter,
                    )? {
                        EvalFlow::Val(v) => last = v,
                        ret @ EvalFlow::Return(_) => return Ok(ret),
                    }
                }
                Ok(EvalFlow::Val(last))
            }
            WireExpr::Call(callee, args) => {
                if let Some(sf) = self_func {
                    if callee == &sf.name && args.len() == sf.params.len() {
                        let mut call_env = Vec::with_capacity(args.len());
                        for a in args {
                            call_env.push(step_val!(a));
                        }
                        let rv = Self::eval_flow(
                            &sf.body,
                            Some(sf),
                            call_depth + 1,
                            &mut call_env,
                            trace,
                            branch_trace,
                            gamma_counter,
                        )?
                        .into_val();
                        return Ok(EvalFlow::Val(rv));
                    }
                }
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(step_val!(a));
                }
                if let Some(res) = eval_v40_builtin_concrete(callee, &eval_args) {
                    return Ok(EvalFlow::Val(res));
                }
                Err(CounterexampleError::EvaluationError(format!(
                    "Cannot concretely evaluate uninterpreted call '{callee}'"
                )))
            }
            WireExpr::FieldAccess(target, field) => {
                let tv = step_val!(target);
                if let ConcreteVal::String(s) = tv {
                    if let Some(json_part) = s.strip_prefix("__struct__:") {
                        if let Ok(map) =
                            serde_json::from_str::<BTreeMap<String, ConcreteVal>>(json_part)
                        {
                            if let Some(v) = map.get(field) {
                                return Ok(EvalFlow::Val(v.clone()));
                            }
                        }
                    }
                }
                Err(CounterexampleError::EvaluationError(format!(
                    "Cannot evaluate field access '.{field}'"
                )))
            }
            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                if dialect == "core" {
                    if op == "theta" && args.len() >= 2 {
                        let k = args.len() - 2;
                        let mut state_vals = Vec::with_capacity(k);
                        for init_e in &args[..k] {
                            state_vals.push(step_val!(init_e));
                        }
                        let base_len = env.len();
                        let mut iters = 0usize;
                        loop {
                            if iters >= 10_000 {
                                return Err(CounterexampleError::EvaluationError(
                                    "Loop iteration limit exceeded in ConcreteEvaluator".into(),
                                ));
                            }
                            iters += 1;
                            for sv in &state_vals {
                                env.push(sv.clone());
                            }
                            let c_flow = Self::eval_flow(
                                &args[k],
                                self_func,
                                call_depth,
                                env,
                                trace,
                                branch_trace,
                                gamma_counter,
                            );
                            let cond_val = match c_flow {
                                Ok(EvalFlow::Val(v)) => v,
                                Ok(ret @ EvalFlow::Return(_)) => {
                                    env.truncate(base_len);
                                    return Ok(ret);
                                }
                                Err(e) => {
                                    env.truncate(base_len);
                                    return Err(e);
                                }
                            };
                            let keep_going = match cond_val {
                                ConcreteVal::Bool(b) => b,
                                ConcreteVal::I64(n) => n != 0,
                                ConcreteVal::U64(n) => n != 0,
                                _ => false,
                            };
                            if !keep_going {
                                env.truncate(base_len);
                                break;
                            }
                            let s_flow = Self::eval_flow(
                                &args[k + 1],
                                self_func,
                                call_depth,
                                env,
                                trace,
                                branch_trace,
                                gamma_counter,
                            );
                            env.truncate(base_len);
                            let next_v = match s_flow? {
                                EvalFlow::Val(v) => v,
                                ret @ EvalFlow::Return(_) => return Ok(ret),
                            };
                            if k == 1 {
                                state_vals[0] = next_v;
                            } else if k > 1 {
                                if let ConcreteVal::String(ref s) = next_v {
                                    if let Some(json_s) = s.strip_prefix("__tuple__:") {
                                        if let Ok(vec_v) =
                                            serde_json::from_str::<Vec<ConcreteVal>>(json_s)
                                        {
                                            if vec_v.len() == k {
                                                state_vals = vec_v;
                                                continue;
                                            }
                                        }
                                    }
                                }
                                state_vals[k - 1] = next_v;
                            }
                        }
                        let final_v = state_vals.pop().unwrap_or(ConcreteVal::Unit);
                        return Ok(EvalFlow::Val(final_v));
                    }
                    if op == "tuple" {
                        let mut vals = Vec::with_capacity(args.len());
                        for a in args {
                            vals.push(step_val!(a));
                        }
                        if let Ok(json_s) = serde_json::to_string(&vals) {
                            return Ok(EvalFlow::Val(ConcreteVal::String(format!(
                                "__tuple__:{json_s}"
                            ))));
                        }
                    }
                    if op.starts_with("ctor_") {
                        let mut vals = Vec::with_capacity(args.len());
                        for a in args {
                            vals.push(step_val!(a));
                        }
                        let mut map = BTreeMap::new();
                        for (idx, v) in vals.into_iter().enumerate() {
                            if let Some((_, fname)) = attrs.get(idx) {
                                map.insert(fname.clone(), v);
                            } else {
                                map.insert(format!("{idx}"), v);
                            }
                        }
                        if let Ok(json_s) = serde_json::to_string(&map) {
                            return Ok(EvalFlow::Val(ConcreteVal::String(format!(
                                "__struct__:{json_s}"
                            ))));
                        }
                    }
                }
                Ok(EvalFlow::Val(ConcreteVal::Unit))
            }
            _ => Ok(EvalFlow::Val(ConcreteVal::Unit)),
        }
    }
}

fn as_f64_concrete(v: &ConcreteVal) -> Option<f64> {
    match v {
        ConcreteVal::Float(f) => Some(*f),
        ConcreteVal::I64(n) => Some(*n as f64),
        ConcreteVal::U64(u) => Some(*u as f64),
        _ => None,
    }
}

fn eval_v40_builtin_concrete(callee: &str, args: &[ConcreteVal]) -> Option<ConcreteVal> {
    match callee {
        "abs_f64" if args.len() == 1 => Some(ConcreteVal::Float(as_f64_concrete(&args[0])?.abs())),
        "abs_f32" if args.len() == 1 => {
            Some(ConcreteVal::Float((as_f64_concrete(&args[0])? as f32).abs() as f64))
        }
        "floor_f64" if args.len() == 1 => {
            Some(ConcreteVal::Float(as_f64_concrete(&args[0])?.floor()))
        }
        "floor_f32" if args.len() == 1 => {
            Some(ConcreteVal::Float((as_f64_concrete(&args[0])? as f32).floor() as f64))
        }
        "sqrt_f64" if args.len() == 1 => {
            Some(ConcreteVal::Float(as_f64_concrete(&args[0])?.sqrt()))
        }
        "sqrt_f32" if args.len() == 1 => {
            Some(ConcreteVal::Float((as_f64_concrete(&args[0])? as f32).sqrt() as f64))
        }
        "rsqrt_f64" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])?;
            let r = if x < 0.0 {
                f64::NAN
            } else if x < 1.0e-300 {
                f64::INFINITY
            } else {
                1.0 / x.sqrt()
            };
            Some(ConcreteVal::Float(r))
        }
        "rsqrt_f32" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])? as f32;
            let r = if x < 0.0 {
                f32::NAN
            } else if x < 1.0e-36 {
                f32::INFINITY
            } else {
                1.0 / x.sqrt()
            };
            Some(ConcreteVal::Float(r as f64))
        }
        "sin_f64" if args.len() == 1 => Some(ConcreteVal::Float(as_f64_concrete(&args[0])?.sin())),
        "sin_f32" if args.len() == 1 => {
            Some(ConcreteVal::Float((as_f64_concrete(&args[0])? as f32).sin() as f64))
        }
        "cos_f64" if args.len() == 1 => Some(ConcreteVal::Float(as_f64_concrete(&args[0])?.cos())),
        "cos_f32" if args.len() == 1 => {
            Some(ConcreteVal::Float((as_f64_concrete(&args[0])? as f32).cos() as f64))
        }
        "exp_f64" if args.len() == 1 => Some(ConcreteVal::Float(as_f64_concrete(&args[0])?.exp())),
        "exp_f32" if args.len() == 1 => {
            Some(ConcreteVal::Float((as_f64_concrete(&args[0])? as f32).exp() as f64))
        }
        "min_f64" if args.len() == 2 => Some(ConcreteVal::Float(
            as_f64_concrete(&args[0])?.min(as_f64_concrete(&args[1])?),
        )),
        "min_f32" if args.len() == 2 => {
            let a = as_f64_concrete(&args[0])? as f32;
            let b = as_f64_concrete(&args[1])? as f32;
            Some(ConcreteVal::Float(a.min(b) as f64))
        }
        "max_f64" if args.len() == 2 => Some(ConcreteVal::Float(
            as_f64_concrete(&args[0])?.max(as_f64_concrete(&args[1])?),
        )),
        "max_f32" if args.len() == 2 => {
            let a = as_f64_concrete(&args[0])? as f32;
            let b = as_f64_concrete(&args[1])? as f32;
            Some(ConcreteVal::Float(a.max(b) as f64))
        }
        "fma_f64" if args.len() == 3 => Some(ConcreteVal::Float(
            as_f64_concrete(&args[0])?
                .mul_add(as_f64_concrete(&args[1])?, as_f64_concrete(&args[2])?),
        )),
        "fma_f32" if args.len() == 3 => {
            let a = as_f64_concrete(&args[0])? as f32;
            let b = as_f64_concrete(&args[1])? as f32;
            let c = as_f64_concrete(&args[2])? as f32;
            Some(ConcreteVal::Float(a.mul_add(b, c) as f64))
        }
        "f64_to_f32" | "i64_to_f32" | "i32_to_f32" if args.len() == 1 => {
            Some(ConcreteVal::Float((as_f64_concrete(&args[0])? as f32) as f64))
        }
        "f32_to_f64"
        | "i64_to_f64"
        | "i32_to_f64"
        | "u32_to_f64"
        | "u64_to_f64"
        | "u32_to_f32"
        | "u64_to_f32"
            if args.len() == 1 =>
        {
            Some(ConcreteVal::Float(as_f64_concrete(&args[0])?))
        }
        "u32_to_u64" if args.len() == 1 => match &args[0] {
            ConcreteVal::U64(u) => Some(ConcreteVal::U64(*u & 0xFFFF_FFFF)),
            ConcreteVal::I64(n) => Some(ConcreteVal::U64((*n as u64) & 0xFFFF_FFFF)),
            _ => None,
        },
        "u64_to_u32" if args.len() == 1 => match &args[0] {
            ConcreteVal::U64(u) => Some(ConcreteVal::U64(*u & 0xFFFF_FFFF)),
            ConcreteVal::I64(n) => Some(ConcreteVal::U64((*n as u64) & 0xFFFF_FFFF)),
            _ => None,
        },
        "u32_to_i64" if args.len() == 1 => match &args[0] {
            ConcreteVal::U64(u) => Some(ConcreteVal::I64((*u & 0xFFFF_FFFF) as i64)),
            ConcreteVal::I64(n) => Some(ConcreteVal::I64(((*n as u64) & 0xFFFF_FFFF) as i64)),
            _ => None,
        },
        "i32_to_i64" | "i64_to_i32" if args.len() == 1 => match &args[0] {
            ConcreteVal::U64(u) => Some(ConcreteVal::I64(sign_extend_bv(*u, 32))),
            ConcreteVal::I64(n) => Some(ConcreteVal::I64(sign_extend_bv(*n as u64, 32))),
            _ => None,
        },
        "u64_to_i64" if args.len() == 1 => match &args[0] {
            ConcreteVal::U64(u) => Some(ConcreteVal::I64(*u as i64)),
            ConcreteVal::I64(n) => Some(ConcreteVal::I64(*n)),
            _ => None,
        },
        "i64_to_u64" if args.len() == 1 => match &args[0] {
            ConcreteVal::U64(u) => Some(ConcreteVal::U64(*u)),
            ConcreteVal::I64(n) => Some(ConcreteVal::U64(*n as u64)),
            _ => None,
        },
        "f32_to_u32_sat" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])? as f32;
            let u = if x.is_nan() || x <= 0.0 {
                0u32
            } else if x >= 4_294_967_296.0_f32 {
                u32::MAX
            } else {
                x as u32
            };
            Some(ConcreteVal::U64(u64::from(u)))
        }
        "f32_to_u64_sat" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])? as f32;
            let u = if x.is_nan() || x <= 0.0 {
                0u64
            } else if x >= 18_446_744_073_709_551_616.0_f32 {
                u64::MAX
            } else {
                x as u64
            };
            Some(ConcreteVal::U64(u))
        }
        "f64_to_u32_sat" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])?;
            let u = if x.is_nan() || x <= 0.0 {
                0u32
            } else if x >= 4_294_967_296.0_f64 {
                u32::MAX
            } else {
                x as u32
            };
            Some(ConcreteVal::U64(u64::from(u)))
        }
        "f64_to_u64_sat" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])?;
            let u = if x.is_nan() || x <= 0.0 {
                0u64
            } else if x >= 18_446_744_073_709_551_616.0_f64 {
                u64::MAX
            } else {
                x as u64
            };
            Some(ConcreteVal::U64(u))
        }
        "f32_to_i64_sat" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])? as f32;
            let n = if x.is_nan() {
                0i64
            } else if x <= -9_223_372_036_854_775_808.0_f32 {
                i64::MIN
            } else if x >= 9_223_372_036_854_775_808.0_f32 {
                i64::MAX
            } else {
                x as i64
            };
            Some(ConcreteVal::I64(n))
        }
        "f64_to_i64_sat" if args.len() == 1 => {
            let x = as_f64_concrete(&args[0])?;
            let n = if x.is_nan() {
                0i64
            } else if x <= -9_223_372_036_854_775_808.0_f64 {
                i64::MIN
            } else if x >= 9_223_372_036_854_775_808.0_f64 {
                i64::MAX
            } else {
                x as i64
            };
            Some(ConcreteVal::I64(n))
        }
        "pack_bgra8_f32" if args.len() == 4 => {
            let to_u8 = |v: &ConcreteVal| -> Option<u32> {
                let f = (as_f64_concrete(v)? as f32).clamp(0.0, 1.0);
                Some((f * 255.0 + 0.5).floor() as u32 & 0xff)
            };
            let r = to_u8(&args[0])?;
            let g = to_u8(&args[1])?;
            let b = to_u8(&args[2])?;
            let a = to_u8(&args[3])?;
            Some(ConcreteVal::U64(u64::from(b | (g << 8) | (r << 16) | (a << 24))))
        }
        _ => None,
    }
}

#[inline]
fn coerce_numeric_float_pair(lv: &ConcreteVal, rv: &ConcreteVal) -> Option<(f64, f64)> {
    match (lv, rv) {
        (ConcreteVal::Float(a), ConcreteVal::Float(b)) => Some((*a, *b)),
        (ConcreteVal::Float(a), ConcreteVal::I64(b)) => Some((*a, *b as f64)),
        (ConcreteVal::Float(a), ConcreteVal::U64(b)) => Some((*a, *b as f64)),
        (ConcreteVal::I64(a), ConcreteVal::Float(b)) => Some((*a as f64, *b)),
        (ConcreteVal::U64(a), ConcreteVal::Float(b)) => Some((*a as f64, *b)),
        _ => None,
    }
}

pub(crate) fn eval_binop(
    op: &str,
    lv: ConcreteVal,
    rv: ConcreteVal,
) -> Result<ConcreteVal, CounterexampleError> {
    if let Some((fa, fb)) = coerce_numeric_float_pair(&lv, &rv) {
        return match op {
            "<" => Ok(ConcreteVal::Bool(fa < fb)),
            "<=" => Ok(ConcreteVal::Bool(fa <= fb)),
            ">" => Ok(ConcreteVal::Bool(fa > fb)),
            ">=" => Ok(ConcreteVal::Bool(fa >= fb)),
            "==" => Ok(ConcreteVal::Bool(fa == fb)),
            "!=" => Ok(ConcreteVal::Bool(fa != fb)),
            "+" => Ok(ConcreteVal::Float(fa + fb)),
            "-" => Ok(ConcreteVal::Float(fa - fb)),
            "*" => Ok(ConcreteVal::Float(fa * fb)),
            "/" | "div" => Ok(ConcreteVal::Float(fa / fb)),
            _ => Err(CounterexampleError::EvaluationError(format!(
                "Unsupported float binary op '{op}'"
            ))),
        };
    }
    match op {
        "<" => match lv.cmp_val(&rv) {
            Some(ord) => Ok(ConcreteVal::Bool(ord == std::cmp::Ordering::Less)),
            None => Err(CounterexampleError::EvaluationError(
                "Type mismatch in <".into(),
            )),
        },
        "<=" => match lv.cmp_val(&rv) {
            Some(ord) => Ok(ConcreteVal::Bool(ord != std::cmp::Ordering::Greater)),
            None => Err(CounterexampleError::EvaluationError(
                "Type mismatch in <=".into(),
            )),
        },
        ">" => match lv.cmp_val(&rv) {
            Some(ord) => Ok(ConcreteVal::Bool(ord == std::cmp::Ordering::Greater)),
            None => Err(CounterexampleError::EvaluationError(
                "Type mismatch in >".into(),
            )),
        },
        ">=" => match lv.cmp_val(&rv) {
            Some(ord) => Ok(ConcreteVal::Bool(ord != std::cmp::Ordering::Less)),
            None => Err(CounterexampleError::EvaluationError(
                "Type mismatch in >=".into(),
            )),
        },
        "==" => match lv.cmp_val(&rv) {
            Some(ord) => Ok(ConcreteVal::Bool(ord == std::cmp::Ordering::Equal)),
            None => Ok(ConcreteVal::Bool(false)),
        },
        "!=" => match lv.cmp_val(&rv) {
            Some(ord) => Ok(ConcreteVal::Bool(ord != std::cmp::Ordering::Equal)),
            None => Ok(ConcreteVal::Bool(true)),
        },
        "&&" | "and" => match (lv, rv) {
            (ConcreteVal::Bool(a), ConcreteVal::Bool(b)) => Ok(ConcreteVal::Bool(a && b)),
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in &&".into(),
            )),
        },
        "||" | "or" => match (lv, rv) {
            (ConcreteVal::Bool(a), ConcreteVal::Bool(b)) => Ok(ConcreteVal::Bool(a || b)),
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in ||".into(),
            )),
        },
        "=>" => match (lv, rv) {
            (ConcreteVal::Bool(a), ConcreteVal::Bool(b)) => Ok(ConcreteVal::Bool(!a || b)),
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in =>".into(),
            )),
        },
        "+" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::I64(a.wrapping_add(b))),
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::U64(a.wrapping_add(b))),
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => {
                Ok(ConcreteVal::I64(a.wrapping_add(b as i64)))
            }
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => {
                Ok(ConcreteVal::U64(a.wrapping_add(b as u64)))
            }
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in +".into(),
            )),
        },
        "-" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::I64(a.wrapping_sub(b))),
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::U64(a.wrapping_sub(b))),
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => {
                Ok(ConcreteVal::I64(a.wrapping_sub(b as i64)))
            }
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => {
                Ok(ConcreteVal::U64(a.wrapping_sub(b as u64)))
            }
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in -".into(),
            )),
        },
        "*" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::I64(a.wrapping_mul(b))),
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::U64(a.wrapping_mul(b))),
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => {
                Ok(ConcreteVal::I64(a.wrapping_mul(b as i64)))
            }
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => {
                Ok(ConcreteVal::U64(a.wrapping_mul(b as u64)))
            }
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in *".into(),
            )),
        },
        "&" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::I64(a & b)),
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::U64(a & b)),
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::I64(a & (b as i64))),
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::U64(a & (b as u64))),
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in &".into(),
            )),
        },
        "|" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::I64(a | b)),
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::U64(a | b)),
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::I64(a | (b as i64))),
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::U64(a | (b as u64))),
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in |".into(),
            )),
        },
        "^" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::I64(a ^ b)),
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::U64(a ^ b)),
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => Ok(ConcreteVal::I64(a ^ (b as i64))),
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => Ok(ConcreteVal::U64(a ^ (b as u64))),
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in ^".into(),
            )),
        },
        "<<" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => {
                Ok(ConcreteVal::I64(a.wrapping_shl(b as u32)))
            }
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => {
                Ok(ConcreteVal::U64(a.wrapping_shl(b as u32)))
            }
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => {
                Ok(ConcreteVal::I64(a.wrapping_shl(b as u32)))
            }
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => {
                Ok(ConcreteVal::U64(a.wrapping_shl(b as u32)))
            }
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in <<".into(),
            )),
        },
        ">>" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => {
                Ok(ConcreteVal::I64(a.wrapping_shr(b as u32)))
            }
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => {
                Ok(ConcreteVal::U64(a.wrapping_shr(b as u32)))
            }
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => {
                Ok(ConcreteVal::I64(a.wrapping_shr(b as u32)))
            }
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => {
                Ok(ConcreteVal::U64(a.wrapping_shr(b as u32)))
            }
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in >>".into(),
            )),
        },
        "/" | "div" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => {
                if b == 0 {
                    Err(CounterexampleError::EvaluationError(
                        "Division by zero".into(),
                    ))
                } else {
                    Ok(ConcreteVal::I64(a.wrapping_div(b)))
                }
            }
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => a.checked_div(b).map(ConcreteVal::U64).ok_or_else(|| {
                CounterexampleError::EvaluationError("Division by zero".into())
            }),
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => {
                if b == 0 {
                    Err(CounterexampleError::EvaluationError(
                        "Division by zero".into(),
                    ))
                } else {
                    Ok(ConcreteVal::I64(a.wrapping_div(b as i64)))
                }
            }
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => {
                if b == 0 {
                    Err(CounterexampleError::EvaluationError(
                        "Division by zero".into(),
                    ))
                } else {
                    Ok(ConcreteVal::U64(a / (b as u64)))
                }
            }
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in /".into(),
            )),
        },
        "%" | "mod" => match (lv, rv) {
            (ConcreteVal::I64(a), ConcreteVal::I64(b)) => {
                if b == 0 {
                    Err(CounterexampleError::EvaluationError(
                        "Modulo by zero".into(),
                    ))
                } else {
                    Ok(ConcreteVal::I64(a.wrapping_rem(b)))
                }
            }
            (ConcreteVal::U64(a), ConcreteVal::U64(b)) => {
                if b == 0 {
                    Err(CounterexampleError::EvaluationError(
                        "Modulo by zero".into(),
                    ))
                } else {
                    Ok(ConcreteVal::U64(a % b))
                }
            }
            (ConcreteVal::I64(a), ConcreteVal::U64(b)) => {
                if b == 0 {
                    Err(CounterexampleError::EvaluationError(
                        "Modulo by zero".into(),
                    ))
                } else {
                    Ok(ConcreteVal::I64(a.wrapping_rem(b as i64)))
                }
            }
            (ConcreteVal::U64(a), ConcreteVal::I64(b)) => {
                if b == 0 {
                    Err(CounterexampleError::EvaluationError(
                        "Modulo by zero".into(),
                    ))
                } else {
                    Ok(ConcreteVal::U64(a % (b as u64)))
                }
            }
            _ => Err(CounterexampleError::EvaluationError(
                "Type mismatch in %".into(),
            )),
        },
        _ => Err(CounterexampleError::EvaluationError(format!(
            "Unsupported binary op '{op}'"
        ))),
    }
}

pub fn format_expr_to_string(expr: &WireExpr) -> String {
    let mut s = String::new();
    format_expr_sexpr(expr, &mut s, 0);
    s
}

pub fn synthesize_counterexample(
    func: &WireFunc,
    raw_z3_model: &str,
    span: Option<SourceSpan>,
) -> Result<SmtCounterexample, CounterexampleError> {
    let mut inputs = parse_z3_model(raw_z3_model)?;
    inputs.retain(|k, _| {
        !k.starts_with("__theta_") && !k.starts_with("__let_") && !k.starts_with("__mut_")
    });
    for (i, p_ty) in func.params.iter().enumerate() {
        let key_v = format!("v_{}", i + 1);
        if let Some(val) = inputs.get_mut(&key_v) {
            if let Some(bits) = val.as_u64() {
                *val = coerce_bv_to_param_type(bits, p_ty);
            }
        } else if matches!(p_ty.trim(), "f32" | "f64") {
            inputs.insert(key_v, ConcreteVal::Float(0.0));
        }
    }
    let record = ConcreteEvaluator::evaluate(func, &inputs)?;

    let mut failing_clause_idx = 0;
    let mut failing_clause_str = String::from("ensures");
    let mut found_failure = false;

    for (idx, ens) in func.ensures.iter().enumerate() {
        let is_satisfied = evaluate_contract_clause(ens, &inputs, &record.return_val, func)?;
        if !is_satisfied {
            failing_clause_idx = idx;
            failing_clause_str = format_expr_to_string(ens);
            found_failure = true;
            break;
        }
    }

    if !found_failure {
        return Err(CounterexampleError::NoViolatedClause);
    }

    let mut evaluated_values = inputs.clone();
    evaluated_values.insert("ret".into(), record.return_val.clone());
    evaluated_values.insert("predicate_truth".into(), ConcreteVal::Bool(false));

    let guidance = format!(
        "Function '{}' returned {} with inputs {:?}, violating postcondition '{}' (index {}). Evaluated predicate truth is false.",
        func.name, record.return_val, inputs, failing_clause_str, failing_clause_idx
    );

    Ok(SmtCounterexample {
        schema: SMT_COUNTEREXAMPLE_SCHEMA.into(),
        status: "VERIFICATION_FAILED".into(),
        error_code: "E0310_POSTCONDITION_VIOLATION".into(),
        function_name: func.name.clone(),
        violated_clause_index: failing_clause_idx,
        violated_clause: failing_clause_str,
        source_span: span,
        counterexample_model: CounterexampleModel {
            inputs,
            evaluated_return: record.return_val,
            branch_trace: record.branch_trace,
            execution_trace: record.execution_trace,
            evaluated_values,
            predicate_truth: false,
        },
        actionable_guidance: guidance,
    })
}

pub fn evaluate_contract_clause(
    clause: &WireExpr,
    inputs: &BTreeMap<String, ConcreteVal>,
    ret_val: &ConcreteVal,
    func: &WireFunc,
) -> Result<bool, CounterexampleError> {
    let mut env = Vec::with_capacity(func.params.len() + 1);
    for i in 0..func.params.len() {
        let key_v = format!("v_{}", i + 1);
        let p_ty = func.params.get(i).map(|s| s.as_str()).unwrap_or("i64");
        let default_val = match p_ty.trim() {
            "u8" | "u16" | "u32" | "u64" | "usize" => ConcreteVal::U64(0),
            "f32" | "f64" => ConcreteVal::Float(0.0),
            "bool" => ConcreteVal::Bool(false),
            "unit" => ConcreteVal::Unit,
            _ => ConcreteVal::I64(0),
        };
        let raw_val = if let Some(v) = inputs.get(&key_v) {
            v.clone()
        } else if let Some(p_name) = func.params.get(i) {
            inputs.get(p_name).cloned().unwrap_or(default_val)
        } else {
            default_val
        };
        let coerced = match raw_val {
            ConcreteVal::Float(v) if p_ty.trim() == "f32" => ConcreteVal::Float((v as f32) as f64),
            ConcreteVal::Float(v) => ConcreteVal::Float(v),
            ConcreteVal::I64(n) => coerce_bv_to_param_type(n as u64, p_ty),
            ConcreteVal::U64(u) => coerce_bv_to_param_type(u, p_ty),
            other => other,
        };
        env.push(coerced);
    }

    let mut trace = Vec::new();
    let mut branch_trace = Vec::new();
    let mut gamma_idx = 0;

    let substituted = substitute_ret(clause, ret_val);
    let val = ConcreteEvaluator::eval_expr(
        &substituted,
        &mut env,
        &mut trace,
        &mut branch_trace,
        &mut gamma_idx,
    )?;

    match val {
        ConcreteVal::Bool(b) => Ok(b),
        _ => Err(CounterexampleError::EvaluationError(
            "Contract clause did not evaluate to Bool".into(),
        )),
    }
}

pub fn substitute_ret(expr: &WireExpr, ret_val: &ConcreteVal) -> WireExpr {
    match expr {
        WireExpr::FreeVar(name) if name == "ret" => match ret_val {
            ConcreteVal::I64(n) => WireExpr::ConstI64(*n),
            ConcreteVal::U64(n) => WireExpr::ConstU64(*n),
            ConcreteVal::Float(v) => WireExpr::ConstF64(v.to_bits()),
            ConcreteVal::Bool(b) => WireExpr::ConstBool(*b),
            _ => WireExpr::ConstUnit,
        },
        WireExpr::Add(l, r) => WireExpr::Add(
            Box::new(substitute_ret(l, ret_val)),
            Box::new(substitute_ret(r, ret_val)),
        ),
        WireExpr::Sub(l, r) => WireExpr::Sub(
            Box::new(substitute_ret(l, ret_val)),
            Box::new(substitute_ret(r, ret_val)),
        ),
        WireExpr::Mul(l, r) => WireExpr::Mul(
            Box::new(substitute_ret(l, ret_val)),
            Box::new(substitute_ret(r, ret_val)),
        ),
        WireExpr::Le(l, r) => WireExpr::Le(
            Box::new(substitute_ret(l, ret_val)),
            Box::new(substitute_ret(r, ret_val)),
        ),
        WireExpr::Eq(l, r) => WireExpr::Eq(
            Box::new(substitute_ret(l, ret_val)),
            Box::new(substitute_ret(r, ret_val)),
        ),
        WireExpr::Binary(op, l, r) => WireExpr::Binary(
            op.clone(),
            Box::new(substitute_ret(l, ret_val)),
            Box::new(substitute_ret(r, ret_val)),
        ),
        WireExpr::Unary(op, e) => {
            WireExpr::Unary(op.clone(), Box::new(substitute_ret(e, ret_val)))
        }
        WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
            Box::new(substitute_ret(c, ret_val)),
            Box::new(substitute_ret(t, ret_val)),
            Box::new(substitute_ret(e, ret_val)),
        ),
        WireExpr::Let(v, b) => WireExpr::Let(
            Box::new(substitute_ret(v, ret_val)),
            Box::new(substitute_ret(b, ret_val)),
        ),
        WireExpr::LetMut(v, b) => WireExpr::LetMut(
            Box::new(substitute_ret(v, ret_val)),
            Box::new(substitute_ret(b, ret_val)),
        ),
        WireExpr::AssignMut(t, v, b) => WireExpr::AssignMut(
            *t,
            Box::new(substitute_ret(v, ret_val)),
            Box::new(substitute_ret(b, ret_val)),
        ),
        WireExpr::RegionScope(r, b) => {
            WireExpr::RegionScope(r.clone(), Box::new(substitute_ret(b, ret_val)))
        }
        WireExpr::Ret(e) => WireExpr::Ret(Box::new(substitute_ret(e, ret_val))),
        WireExpr::Call(f, args) => WireExpr::Call(
            f.clone(),
            args.iter().map(|a| substitute_ret(a, ret_val)).collect(),
        ),
        WireExpr::Block(stmts) => {
            WireExpr::Block(stmts.iter().map(|s| substitute_ret(s, ret_val)).collect())
        }
        other => other.clone(),
    }
}
