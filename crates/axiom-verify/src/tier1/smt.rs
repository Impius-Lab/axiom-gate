#![forbid(unsafe_code)]

use super::vcgen::VerificationCondition;
use axiom_codec::wire::sexpr::{parse_sexpr_tokens, SExpr};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Mutex, OnceLock};

const MAX_PROOF_CACHE_ENTRIES: usize = 4096;

fn verified_fp_lemma_cache() -> &'static Mutex<BTreeSet<[u8; 32]>> {
    static CACHE: OnceLock<Mutex<BTreeSet<[u8; 32]>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(BTreeSet::new()))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtError {
    SolverNotFound { attempted_paths: Vec<PathBuf> },
    SpawnFailed { binary: PathBuf, reason: String },
    IoError { message: String },
    ProcessCrashed { exit_code: Option<i32>, stderr: String },
    Timeout { timeout_ms: u64 },
    ParseError { message: String, raw_output: String },
    UnknownVerdict { reason: String },
    ProtocolViolation { expected: String, found: String },
    FrameUnderflow,
}

impl std::fmt::Display for SmtError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::SolverNotFound { attempted_paths } => {
                writeln!(f, "Z3 SMT solver binary not found. Attempted paths:")?;
                for p in attempted_paths {
                    writeln!(f, "  - {}", p.display())?;
                }
                write!(
                    f,
                    "Set AXIOM_Z3_PATH or ensure z3 is on PATH or in experiments/.venv/bin/z3.exe"
                )
            }
            Self::SpawnFailed { binary, reason } => {
                write!(f, "Failed to spawn Z3 at {}: {}", binary.display(), reason)
            }
            Self::IoError { message } => write!(f, "Z3 I/O error: {message}"),
            Self::ProcessCrashed { exit_code, stderr } => {
                write!(f, "Z3 process crashed (exit {exit_code:?}): {stderr}")
            }
            Self::Timeout { timeout_ms } => {
                write!(f, "Z3 query timed out after {timeout_ms} ms")
            }
            Self::ParseError {
                message,
                raw_output,
            } => {
                write!(
                    f,
                    "Z3 output parse error: {message}\nRaw output:\n{raw_output}"
                )
            }
            Self::UnknownVerdict { reason } => {
                write!(f, "Z3 returned 'unknown': {reason}")
            }
            Self::ProtocolViolation { expected, found } => {
                write!(
                    f,
                    "Z3 protocol violation: expected '{expected}', found '{found}'"
                )
            }
            Self::FrameUnderflow => write!(f, "Z3 push/pop frame underflow: cannot pop depth 0"),
        }
    }
}

impl std::error::Error for SmtError {}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtVerdict {
    Unsat,
    Sat(SmtModel),
    Unknown { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct SmtModel {
    pub assignments: BTreeMap<String, SmtValue>,
    pub raw_sexpr: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtValue {
    BitVec { val: u64, width: u32 },
    Int(i64),
    Bool(bool),
    Raw(String),
}

impl std::fmt::Display for SmtValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BitVec { val, .. } => write!(f, "{val}"),
            Self::Int(n) => write!(f, "{n}"),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Raw(s) => write!(f, "{s}"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Z3Config {
    pub custom_binary_path: Option<PathBuf>,
    pub timeout_ms: u64,
    pub produce_models: bool,
}

impl Default for Z3Config {
    fn default() -> Self {
        Self {
            custom_binary_path: None,
            timeout_ms: 5000,
            produce_models: true,
        }
    }
}

pub trait SmtProver {
    fn verify_vc(&mut self, vc: &VerificationCondition) -> Result<SmtVerdict, SmtError>;
    fn check_sat_raw(&mut self, smt_script: &str) -> Result<SmtVerdict, SmtError>;
}

pub struct Z3ProcessDriver {
    child: Child,
    stdin: BufWriter<std::process::ChildStdin>,
    stdout: BufReader<std::process::ChildStdout>,
    config: Z3Config,
    active_scope_depth: usize,
    proof_cache: BTreeMap<[u8; 32], SmtVerdict>,
}

impl Drop for Z3ProcessDriver {
    fn drop(&mut self) {
        let _ = self.stdin.write_all(b"(exit)\n");
        let _ = self.stdin.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Z3ProcessDriver {
    pub fn discover_binary(custom: Option<&Path>) -> Result<PathBuf, SmtError> {
        let mut candidates = Vec::new();

        if let Some(p) = custom {
            if p.is_file() {
                return Ok(p.to_path_buf());
            }
            candidates.push(p.to_path_buf());
        }
        if let Ok(env_path) = std::env::var("AXIOM_Z3_PATH") {
            let p = PathBuf::from(env_path);
            if p.is_file() {
                return Ok(p);
            }
            candidates.push(p);
        }

        let mut search_roots = Vec::new();
        if let Ok(cd) = std::env::current_dir() {
            search_roots.push(cd);
        }
        if let Ok(md) = std::env::var("CARGO_MANIFEST_DIR") {
            search_roots.push(PathBuf::from(md));
        }

        for root in &search_roots {
            let mut curr = Some(root.as_path());
            for _ in 0..6 {
                if let Some(dir) = curr {
                    let probe_list = [
                        dir.join("experiments/.venv/bin/z3.exe"),
                        dir.join("experiments/.venv/Scripts/z3.exe"),
                        dir.join("experiments/.venv/bin/z3"),
                        dir.join(".venv/bin/z3.exe"),
                        dir.join(".venv/Scripts/z3.exe"),
                        dir.join(".venv/bin/z3"),
                    ];
                    for c in &probe_list {
                        if c.is_file() {
                            return Ok(c.clone());
                        }
                        candidates.push(c.clone());
                    }
                    curr = dir.parent();
                } else {
                    break;
                }
            }
        }

        candidates.push(PathBuf::from("z3.exe"));
        candidates.push(PathBuf::from("z3"));

        if Command::new("z3").arg("-version").output().is_ok() {
            return Ok(PathBuf::from("z3"));
        }

        Err(SmtError::SolverNotFound {
            attempted_paths: candidates,
        })
    }

    pub fn new(config: Z3Config) -> Result<Self, SmtError> {
        let binary_path = Self::discover_binary(config.custom_binary_path.as_deref())?;

        let mut child = Command::new(&binary_path)
            .arg("-in")
            .arg("-smt2")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| SmtError::SpawnFailed {
                binary: binary_path.clone(),
                reason: e.to_string(),
            })?;

        let stdin = BufWriter::new(child.stdin.take().ok_or_else(|| SmtError::IoError {
            message: "Failed to open child stdin".into(),
        })?);

        let stdout = BufReader::new(child.stdout.take().ok_or_else(|| SmtError::IoError {
            message: "Failed to open child stdout".into(),
        })?);

        let mut driver = Self {
            child,
            stdin,
            stdout,
            config,
            active_scope_depth: 0,
            proof_cache: BTreeMap::new(),
        };

        driver.send_line("(set-option :print-success false)")?;
        if driver.config.produce_models {
            driver.send_line("(set-option :produce-models true)")?;
        }
        driver.send_line(&format!(
            "(set-option :timeout {})",
            driver.config.timeout_ms
        ))?;
        driver.send_line("(set-logic ALL)")?;

        Ok(driver)
    }

    pub fn send_raw_command(&mut self, line: &str) -> Result<(), SmtError> {
        self.send_line(line)
    }

    pub fn kill_process(&mut self) -> Result<(), SmtError> {
        let _ = self.child.kill();
        let _ = self.child.wait();
        Ok(())
    }

    fn send_line(&mut self, line: &str) -> Result<(), SmtError> {
        self.stdin
            .write_all(line.as_bytes())
            .and_then(|_| self.stdin.write_all(b"\n"))
            .and_then(|_| self.stdin.flush())
            .map_err(|e| SmtError::IoError {
                message: e.to_string(),
            })
    }

    fn read_line(&mut self) -> Result<String, SmtError> {
        let mut buf = String::new();
        let bytes_read = self
            .stdout
            .read_line(&mut buf)
            .map_err(|e| SmtError::IoError {
                message: e.to_string(),
            })?;
        if bytes_read == 0 {
            return Err(SmtError::ProcessCrashed {
                exit_code: None,
                stderr: "Unexpected EOF while reading line from Z3 process".into(),
            });
        }

        let trimmed = buf.trim().to_string();
        if trimmed.starts_with("(error ") {
            return Err(SmtError::ProcessCrashed {
                exit_code: None,
                stderr: trimmed,
            });
        }
        Ok(trimmed)
    }

    pub fn push(&mut self) -> Result<(), SmtError> {
        self.send_line("(push 1)")?;
        self.active_scope_depth += 1;
        Ok(())
    }

    pub fn pop(&mut self) -> Result<(), SmtError> {
        if self.active_scope_depth == 0 {
            return Err(SmtError::FrameUnderflow);
        }
        self.send_line("(pop 1)")?;
        self.active_scope_depth -= 1;
        Ok(())
    }

    fn reset_with_timeout(&mut self, timeout_ms: u64) -> Result<(), SmtError> {
        self.send_line("(reset)")?;
        self.active_scope_depth = 0;
        self.send_line("(set-option :print-success false)")?;
        if self.config.produce_models {
            self.send_line("(set-option :produce-models true)")?;
        }
        self.send_line(&format!("(set-option :timeout {timeout_ms})"))?;
        self.send_line("(set-logic ALL)")
    }

    fn cache_unsat_digest(&mut self, digest: [u8; 32]) {
        if self.proof_cache.len() >= MAX_PROOF_CACHE_ENTRIES {
            if let Some(&first_key) = self.proof_cache.keys().next() {
                self.proof_cache.remove(&first_key);
            }
        }
        self.proof_cache.insert(digest, SmtVerdict::Unsat);
    }

    fn recover_clean_session(&mut self) {
        let saved_cache = std::mem::take(&mut self.proof_cache);
        let cfg = self.config.clone();
        let _ = self.kill_process();
        if let Ok(mut fresh) = Self::new(cfg) {
            fresh.proof_cache = saved_cache;
            *self = fresh;
        } else {
            self.proof_cache = saved_cache;
        }
    }

    fn verify_float_vc_with_timeout(
        &mut self,
        vc: &VerificationCondition,
        timeout_ms: u64,
        restore_after: bool,
    ) -> Result<SmtVerdict, SmtError> {
        if let Some(cached) = self.proof_cache.get(&vc.blake3_digest) {
            return Ok(cached.clone());
        }
        self.reset_with_timeout(timeout_ms)?;
        let res = self.execute_query_inside_frame(vc);
        if res.is_err() {
            self.recover_clean_session();
            return res;
        }
        if restore_after {
            let base_timeout = self.config.timeout_ms;
            let _ = self.reset_with_timeout(base_timeout);
        }
        if let Ok(SmtVerdict::Unsat) = &res {
            self.cache_unsat_digest(vc.blake3_digest);
        }
        res
    }

    pub fn verify(&mut self, vc: &VerificationCondition) -> Result<SmtVerdict, SmtError> {
        if let Some(cached) = self.proof_cache.get(&vc.blake3_digest) {
            return Ok(cached.clone());
        }

        let is_float_vc = vc.declarations.iter().any(|(_, s)| s.is_float())
            || vc.smt_lib2.contains("FloatingPoint")
            || vc.smt_lib2.contains("to_fp")
            || vc.smt_lib2.contains("(fp.");

        if is_float_vc && self.active_scope_depth == 0 {
            let plans = super::vcgen::decompose_float_range_vc(vc);
            let lemma_timeout = self.config.timeout_ms.clamp(500, 2_500);
            for (lemma_vcs, abstract_vc) in &plans {
                let mut all_lemmas_unsat = true;
                for lvc in lemma_vcs {
                    let already_certified = verified_fp_lemma_cache()
                        .lock()
                        .map(|g| g.contains(&lvc.blake3_digest))
                        .unwrap_or(false);
                    if already_certified {
                        continue;
                    }
                    match self.verify_float_vc_with_timeout(lvc, lemma_timeout, false) {
                        Ok(SmtVerdict::Unsat) => {
                            if let Ok(mut g) = verified_fp_lemma_cache().lock() {
                                if g.len() < MAX_PROOF_CACHE_ENTRIES {
                                    g.insert(lvc.blake3_digest);
                                }
                            }
                        }
                        _ => {
                            all_lemmas_unsat = false;
                            break;
                        }
                    }
                }
                if all_lemmas_unsat {
                    if let Ok(SmtVerdict::Unsat) =
                        self.verify_float_vc_with_timeout(abstract_vc, lemma_timeout, true)
                    {
                        self.cache_unsat_digest(vc.blake3_digest);
                        return Ok(SmtVerdict::Unsat);
                    }
                }
            }
            let fp_timeout = self.config.timeout_ms.max(20_000);
            return self.verify_float_vc_with_timeout(vc, fp_timeout, true);
        }

        self.push()?;
        let result = self.execute_query_inside_frame(vc);
        if result.is_err() {
            self.recover_clean_session();
        } else {
            let _ = self.pop();
        }

        let verdict = result?;

        if let SmtVerdict::Unsat = &verdict {
            self.cache_unsat_digest(vc.blake3_digest);
        }

        Ok(verdict)
    }

    fn execute_query_inside_frame(
        &mut self,
        vc: &VerificationCondition,
    ) -> Result<SmtVerdict, SmtError> {
        for (name, sort) in &vc.declarations {
            self.send_line(&format!("(declare-const {} {})", name, sort.smt_name()))?;
        }
        let uf_decls = super::vcgen::collect_formula_uf_decls(&vc.formula);
        for (uf_name, (param_sorts, ret_sort)) in &uf_decls {
            let params_str: Vec<String> = param_sorts.iter().map(|s| s.smt_name()).collect();
            self.send_line(&format!(
                "(declare-fun {} ({}) {})",
                uf_name,
                params_str.join(" "),
                ret_sort.smt_name()
            ))?;
        }

        let mut assert_line = String::with_capacity(256);
        assert_line.push_str("(assert (not ");
        super::vcgen::serialize_formula(&vc.formula, vc.logic, &mut assert_line);
        assert_line.push_str("))");
        self.send_line(&assert_line)?;

        self.send_line("(check-sat)")?;
        let status = self.read_line()?;

        match status.as_str() {
            "unsat" => Ok(SmtVerdict::Unsat),
            "sat" => {
                self.send_line("(get-model)")?;
                let model_str = self.read_s_expression_block()?;
                let model = parse_z3_model(&model_str)?;
                Ok(SmtVerdict::Sat(model))
            }
            "unknown" => {
                self.send_line("(get-info :reason-unknown)")?;
                let reason = self.read_line()?;
                Ok(SmtVerdict::Unknown { reason })
            }
            other => Err(SmtError::ProtocolViolation {
                expected: "'unsat', 'sat', or 'unknown'".into(),
                found: other.into(),
            }),
        }
    }

    pub fn check_sat_raw_script(&mut self, script: &str) -> Result<SmtVerdict, SmtError> {
        let is_float_script = script.contains("FloatingPoint")
            || script.contains("to_fp")
            || script.contains("(fp.");
        if is_float_script && self.active_scope_depth == 0 {
            self.send_line("(set-option :timeout 100)")?;
        }
        self.push()?;

        let inner_res: Result<SmtVerdict, SmtError> = (|| {
            for line in script.lines() {
                let trimmed = line.trim();
                if !trimmed.is_empty()
                    && !trimmed.starts_with(';')
                    && !trimmed.starts_with("(set-logic")
                    && !trimmed.starts_with("(check-sat")
                    && !trimmed.starts_with("(get-model")
                    && !trimmed.starts_with("(exit")
                {
                    self.send_line(trimmed)?;
                }
            }

            self.send_line("(check-sat)")?;
            let status = self.read_line()?;
            match status.as_str() {
                "unsat" => Ok(SmtVerdict::Unsat),
                "sat" => {
                    self.send_line("(get-model)")?;
                    let model_str = self.read_s_expression_block()?;
                    let model = parse_z3_model(&model_str)?;
                    Ok(SmtVerdict::Sat(model))
                }
                "unknown" => {
                    self.send_line("(get-info :reason-unknown)")?;
                    let reason = self.read_line()?;
                    Ok(SmtVerdict::Unknown { reason })
                }
                other => Err(SmtError::ProtocolViolation {
                    expected: "'unsat', 'sat', or 'unknown'".into(),
                    found: other.into(),
                }),
            }
        })();

        if inner_res.is_err() {
            self.recover_clean_session();
            return inner_res;
        }

        let _ = self.pop();
        let verdict = inner_res;
        if is_float_script && self.active_scope_depth == 0 {
            let base_timeout = self.config.timeout_ms;
            let _ = self.send_line(&format!("(set-option :timeout {base_timeout})"));
        }

        if matches!(verdict, Ok(SmtVerdict::Unknown { .. }))
            && self.active_scope_depth == 0
            && is_float_script
        {
            let fp_timeout = self.config.timeout_ms.max(20_000);
            self.reset_with_timeout(fp_timeout)?;
            for line in script.lines() {
                let trimmed = line.trim();
                if !trimmed.is_empty()
                    && !trimmed.starts_with(';')
                    && !trimmed.starts_with("(set-logic")
                    && !trimmed.starts_with("(check-sat")
                    && !trimmed.starts_with("(get-model")
                    && !trimmed.starts_with("(exit")
                {
                    self.send_line(trimmed)?;
                }
            }
            self.send_line("(check-sat)")?;
            let retry_status = self.read_line()?;
            let retry_verdict = match retry_status.as_str() {
                "unsat" => Ok(SmtVerdict::Unsat),
                "sat" => {
                    self.send_line("(get-model)")?;
                    let model_str = self.read_s_expression_block()?;
                    let model = parse_z3_model(&model_str)?;
                    Ok(SmtVerdict::Sat(model))
                }
                "unknown" => {
                    self.send_line("(get-info :reason-unknown)")?;
                    let reason = self.read_line()?;
                    Ok(SmtVerdict::Unknown { reason })
                }
                other => Err(SmtError::ProtocolViolation {
                    expected: "'unsat', 'sat', or 'unknown'".into(),
                    found: other.into(),
                }),
            };
            let base_timeout = self.config.timeout_ms;
            let _ = self.reset_with_timeout(base_timeout);
            return retry_verdict;
        }

        verdict
    }

    /// Reads a balanced SMT-LIB2 S-expression block while respecting string literals,
    /// `|...|` quoted symbols, and `;` line comments.
    fn read_s_expression_block(&mut self) -> Result<String, SmtError> {
        let mut depth: i64 = 0;
        let mut started = false;
        let mut in_string = false;
        let mut in_pipe = false;
        let mut escape_next = false;
        let mut full = String::new();

        loop {
            let mut line = String::new();
            let bytes_read = self
                .stdout
                .read_line(&mut line)
                .map_err(|e| SmtError::IoError {
                    message: e.to_string(),
                })?;
            if bytes_read == 0 {
                return Err(SmtError::ProcessCrashed {
                    exit_code: None,
                    stderr: "Unexpected EOF while reading S-expression from Z3 process".into(),
                });
            }

            let mut chars = line.chars().peekable();
            while let Some(ch) = chars.next() {
                if in_string {
                    if escape_next {
                        escape_next = false;
                    } else if ch == '\\' {
                        escape_next = true;
                    } else if ch == '"' {
                        if chars.peek() == Some(&'"') {
                            let _ = chars.next();
                        } else {
                            in_string = false;
                        }
                    }
                    continue;
                }
                if in_pipe {
                    if ch == '|' {
                        in_pipe = false;
                    }
                    continue;
                }
                match ch {
                    ';' => break, // SMT-LIB2 comment to end of line
                    '"' => in_string = true,
                    '|' => in_pipe = true,
                    '(' => {
                        started = true;
                        depth += 1;
                    }
                    ')' => {
                        depth -= 1;
                    }
                    _ => {}
                }
            }

            full.push_str(&line);
            if started && depth <= 0 {
                break;
            }
        }

        Ok(full)
    }
}

impl SmtProver for Z3ProcessDriver {
    fn verify_vc(&mut self, vc: &VerificationCondition) -> Result<SmtVerdict, SmtError> {
        self.verify(vc)
    }

    fn check_sat_raw(&mut self, smt_script: &str) -> Result<SmtVerdict, SmtError> {
        self.check_sat_raw_script(smt_script)
    }
}

fn parse_negated_u128_to_i64(mag_str: &str) -> Option<i64> {
    let mag: u128 = mag_str.parse().ok()?;
    if mag == (i64::MIN.unsigned_abs() as u128) {
        Some(i64::MIN)
    } else if mag <= (i64::MAX as u128) {
        Some(-(mag as i64))
    } else {
        None
    }
}

fn sexpr_to_smt_value(sexpr: &SExpr, sort_width_hint: Option<u32>) -> SmtValue {
    match sexpr {
        SExpr::Atom(s, _) => {
            if let Some(hex_str) = s.strip_prefix("#x") {
                let width = sort_width_hint.unwrap_or((hex_str.len() * 4) as u32);
                let val = u64::from_str_radix(hex_str, 16).unwrap_or(0);
                SmtValue::BitVec { val, width }
            } else if let Some(bin_str) = s.strip_prefix("#b") {
                let width = sort_width_hint.unwrap_or(bin_str.len() as u32);
                let val = u64::from_str_radix(bin_str, 2).unwrap_or(0);
                SmtValue::BitVec { val, width }
            } else if s == "true" {
                SmtValue::Bool(true)
            } else if s == "false" {
                SmtValue::Bool(false)
            } else if let Ok(n) = s.parse::<i64>() {
                SmtValue::Int(n)
            } else {
                SmtValue::Raw(s.clone())
            }
        }
        SExpr::List(items, _) => {
            if items.len() == 2 {
                if let (SExpr::Atom(op, _), SExpr::Atom(num_str, _)) = (&items[0], &items[1]) {
                    if op == "-" {
                        if let Some(n) = parse_negated_u128_to_i64(num_str) {
                            return SmtValue::Int(n);
                        }
                    }
                }
            } else if items.len() == 3 {
                if let (SExpr::Atom(u, _), SExpr::Atom(bv_tok, _), SExpr::Atom(w_tok, _)) =
                    (&items[0], &items[1], &items[2])
                {
                    if u == "_" {
                        if let (Some(num_str), Ok(width)) =
                            (bv_tok.strip_prefix("bv"), w_tok.parse::<u32>())
                        {
                            if let Ok(val) = num_str.parse::<u64>() {
                                return SmtValue::BitVec { val, width };
                            }
                        }
                    }
                }
            }
            SmtValue::Raw(format!("{sexpr:?}"))
        }
        SExpr::StringLit(s, _) => SmtValue::Raw(s.clone()),
    }
}

fn extract_bv_sort_width(sexpr: &SExpr) -> Option<u32> {
    if let SExpr::List(items, _) = sexpr {
        if items.len() == 3 {
            if let (SExpr::Atom(u, _), SExpr::Atom(bv, _), SExpr::Atom(w, _)) =
                (&items[0], &items[1], &items[2])
            {
                if u == "_" && bv == "BitVec" {
                    return w.parse::<u32>().ok();
                }
            }
        }
    }
    None
}

pub fn parse_z3_model(raw: &str) -> Result<SmtModel, SmtError> {
    let mut assignments = BTreeMap::new();
    let trimmed = raw.trim();
    let body = trimmed.strip_prefix("sat").map(str::trim).unwrap_or(trimmed);
    if body.is_empty() {
        return Ok(SmtModel {
            assignments,
            raw_sexpr: raw.to_string(),
        });
    }

    if let Ok(sexprs) = parse_sexpr_tokens(body) {
        for top in &sexprs {
            if let SExpr::List(entries, _) = top {
                for entry in entries {
                    if let SExpr::List(items, _) = entry {
                        if items.len() >= 5 {
                            if let (SExpr::Atom(head, _), SExpr::Atom(var_name, _)) =
                                (&items[0], &items[1])
                            {
                                if head == "define-fun" {
                                    let width_hint = extract_bv_sort_width(&items[3]);
                                    let val = sexpr_to_smt_value(&items[4], width_hint);
                                    assignments.insert(var_name.clone(), val);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(SmtModel {
        assignments,
        raw_sexpr: raw.to_string(),
    })
}
