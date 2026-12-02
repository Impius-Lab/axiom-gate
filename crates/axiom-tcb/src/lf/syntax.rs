#![forbid(unsafe_code)]

use serde::{de, Deserialize, Deserializer, Serialize, Serializer};
use std::collections::HashMap;
use std::fmt::Write;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone)]
pub struct PtrPair(pub Arc<Term>, pub Arc<Term>);
impl PartialEq for PtrPair {
    fn eq(&self, o: &Self) -> bool { Arc::ptr_eq(&self.0, &o.0) && Arc::ptr_eq(&self.1, &o.1) }
}
impl Eq for PtrPair {}
impl Hash for PtrPair {
    fn hash<H: Hasher>(&self, s: &mut H) {
        (Arc::as_ptr(&self.0) as usize, Arc::as_ptr(&self.1) as usize).hash(s);
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kind {
    Type,
    Pi { param_type: Arc<Type>, body: Arc<Kind> },
}

impl Kind {
    pub fn pi(param_type: Type, body: Kind) -> Self {
        Kind::Pi { param_type: Arc::new(param_type), body: Arc::new(body) }
    }
}

#[derive(Clone, Debug, Eq, Serialize, Deserialize)]
pub enum Type {
    Const(String),
    App { func: Arc<Type>, arg: Arc<Term> },
    Pi { param_type: Arc<Type>, body: Arc<Type> },
}

impl PartialEq for Type {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Const(a), Self::Const(b)) => a == b,
            (Self::App { func: f1, arg: a1 }, Self::App { func: f2, arg: a2 }) => {
                (Arc::ptr_eq(f1, f2) || f1 == f2) && (Arc::ptr_eq(a1, a2) || a1 == a2)
            }
            (Self::Pi { param_type: p1, body: b1 }, Self::Pi { param_type: p2, body: b2 }) => {
                (Arc::ptr_eq(p1, p2) || p1 == p2) && (Arc::ptr_eq(b1, b2) || b1 == b2)
            }
            _ => false,
        }
    }
}

impl Type {
    pub fn con(name: impl Into<String>) -> Self { Type::Const(name.into()) }
    pub fn app(func: Type, arg: Term) -> Self { Type::App { func: Arc::new(func), arg: Arc::new(arg) } }
    pub fn pi(param_type: Type, body: Type) -> Self { Type::Pi { param_type: Arc::new(param_type), body: Arc::new(body) } }
}

#[derive(Clone, Debug, Eq)]
pub enum Term {
    Const(String),
    Var(u32),
    Lam { param_type: Arc<Type>, body: Arc<Term> },
    App { func: Arc<Term>, arg: Arc<Term> },
}

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Const(a), Self::Const(b)) => a == b,
            (Self::Var(a), Self::Var(b)) => a == b,
            (Self::Lam { param_type: p1, body: b1 }, Self::Lam { param_type: p2, body: b2 }) => {
                (Arc::ptr_eq(p1, p2) || p1 == p2) && (Arc::ptr_eq(b1, b2) || b1 == b2)
            }
            (Self::App { func: f1, arg: a1 }, Self::App { func: f2, arg: a2 }) => {
                (Arc::ptr_eq(f1, f2) || f1 == f2) && (Arc::ptr_eq(a1, a2) || a1 == a2)
            }
            _ => false,
        }
    }
}

impl Term {
    pub fn con(name: impl Into<String>) -> Self { Term::Const(name.into()) }
    pub fn var(idx: u32) -> Self { Term::Var(idx) }
    pub fn lam(param_type: Type, body: Term) -> Self { Term::Lam { param_type: Arc::new(param_type), body: Arc::new(body) } }
    pub fn app(func: Term, arg: Term) -> Self { Term::App { func: Arc::new(func), arg: Arc::new(arg) } }
}

type DagMemo = HashMap<(u8, usize, usize), [u8; 32]>;

fn mix_pair(tag: u8, a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(&[tag]);
    h.update(a);
    h.update(b);
    *h.finalize().as_bytes()
}

fn mix_str(tag: u8, s: &str) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(&[tag]);
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
    *h.finalize().as_bytes()
}

fn hash_type_dag(ty: &Type, memo: &mut DagMemo) -> [u8; 32] {
    match ty {
        Type::Const(s) => mix_str(10, s),
        Type::App { func, arg } => {
            let key = (11, Arc::as_ptr(func) as usize, Arc::as_ptr(arg) as usize);
            if let Some(d) = memo.get(&key) { return *d; }
            let d = mix_pair(11, &hash_type_dag(func, memo), &hash_term_dag(arg, memo));
            memo.insert(key, d);
            d
        }
        Type::Pi { param_type, body } => {
            let key = (12, Arc::as_ptr(param_type) as usize, Arc::as_ptr(body) as usize);
            if let Some(d) = memo.get(&key) { return *d; }
            let d = mix_pair(12, &hash_type_dag(param_type, memo), &hash_type_dag(body, memo));
            memo.insert(key, d);
            d
        }
    }
}

fn hash_term_dag(term: &Term, memo: &mut DagMemo) -> [u8; 32] {
    match term {
        Term::Const(s) => mix_str(1, s),
        Term::Var(i) => {
            let mut h = blake3::Hasher::new();
            h.update(&[2]);
            h.update(&i.to_le_bytes());
            *h.finalize().as_bytes()
        }
        Term::Lam { param_type, body } => {
            let key = (3, Arc::as_ptr(param_type) as usize, Arc::as_ptr(body) as usize);
            if let Some(d) = memo.get(&key) { return *d; }
            let d = mix_pair(3, &hash_type_dag(param_type, memo), &hash_term_dag(body, memo));
            memo.insert(key, d);
            d
        }
        Term::App { func, arg } => {
            let key = (4, Arc::as_ptr(func) as usize, Arc::as_ptr(arg) as usize);
            if let Some(d) = memo.get(&key) { return *d; }
            let d = mix_pair(4, &hash_term_dag(func, memo), &hash_term_dag(arg, memo));
            memo.insert(key, d);
            d
        }
    }
}

pub(crate) fn merkle_hash_term(root: &Term) -> [u8; 32] {
    let mut memo = DagMemo::new();
    hash_term_dag(root, &mut memo)
}

enum EncFrame<'a> { Term(&'a Term), FinishTerm([u8; 32], char), Type(&'a Type), Op(char) }

pub(crate) fn encode_postfix_term(root: &Term) -> String {
    let mut out = String::from("RPN1:");
    let mut memo = DagMemo::new();
    let _ = hash_term_dag(root, &mut memo);
    let mut seen: HashMap<[u8; 32], usize> = HashMap::new();
    let mut stack = vec![EncFrame::Term(root)];
    while let Some(frame) = stack.pop() {
        match frame {
            EncFrame::Op(ch) => out.push(ch),
            EncFrame::FinishTerm(digest, ch) => {
                out.push(ch);
                seen.insert(digest, seen.len());
            }
            EncFrame::Term(t) => {
                let digest = hash_term_dag(t, &mut memo);
                if let Some(&id) = seen.get(&digest) {
                    let _ = write!(out, "R{id};");
                    continue;
                }
                match t {
                    Term::Const(s) => { let _ = write!(out, "C{}:{s}", s.len()); seen.insert(digest, seen.len()); }
                    Term::Var(i) => { let _ = write!(out, "V{i};"); seen.insert(digest, seen.len()); }
                    Term::Lam { param_type, body } => {
                        stack.push(EncFrame::FinishTerm(digest, 'L'));
                        stack.push(EncFrame::Term(body));
                        stack.push(EncFrame::Type(param_type));
                    }
                    Term::App { func, arg } => {
                        stack.push(EncFrame::FinishTerm(digest, 'A'));
                        stack.push(EncFrame::Term(arg));
                        stack.push(EncFrame::Term(func));
                    }
                }
            }
            EncFrame::Type(Type::Const(s)) => { let _ = write!(out, "c{}:{s}", s.len()); }
            EncFrame::Type(Type::App { func, arg }) => {
                stack.push(EncFrame::Op('a'));
                stack.push(EncFrame::Term(arg));
                stack.push(EncFrame::Type(func));
            }
            EncFrame::Type(Type::Pi { param_type, body }) => {
                stack.push(EncFrame::Op('p'));
                stack.push(EncFrame::Type(body));
                stack.push(EncFrame::Type(param_type));
            }
        }
    }
    out
}

fn decode_postfix_term(raw: &str) -> Result<Term, String> {
    let s = raw.strip_prefix("RPN1:").ok_or("missing RPN1 prefix")?;
    let (bytes, mut pos, mut steps) = (s.as_bytes(), 0usize, 0usize);
    let (mut terms, mut memo, mut types) = (Vec::<Arc<Term>>::new(), Vec::<Arc<Term>>::new(), Vec::<Arc<Type>>::new());
    while pos < bytes.len() {
        steps += 1;
        if steps > 131_072 { return Err("LF term token limit exceeded".into()); }
        let tag = bytes[pos];
        pos += 1;
        match tag {
            b'C' | b'c' => {
                let colon = s[pos..].find(':').ok_or("missing ':'")? + pos;
                let len: usize = s[pos..colon].parse().map_err(|_| "bad len")?;
                let end = colon.checked_add(1).and_then(|x| x.checked_add(len)).ok_or("overflow")?;
                let name = s.get(colon + 1..end).ok_or("oob")?.to_string();
                pos = end;
                if tag == b'C' { let t = Arc::new(Term::Const(name)); memo.push(t.clone()); terms.push(t); }
                else { types.push(Arc::new(Type::Const(name))); }
            }
            b'V' => {
                let semi = s[pos..].find(';').ok_or("missing ';'")? + pos;
                let t = Arc::new(Term::Var(s[pos..semi].parse().map_err(|_| "bad var")?));
                pos = semi + 1;
                memo.push(t.clone());
                terms.push(t);
            }
            b'R' => {
                let semi = s[pos..].find(';').ok_or("missing ';'")? + pos;
                let id: usize = s[pos..semi].parse().map_err(|_| "bad ref")?;
                pos = semi + 1;
                terms.push(memo.get(id).ok_or("dangling RPN ref")?.clone());
            }
            b'A' => {
                let (arg, func) = (terms.pop().ok_or("underflow")?, terms.pop().ok_or("underflow")?);
                let t = Arc::new(Term::App { func, arg });
                memo.push(t.clone());
                terms.push(t);
            }
            b'L' => {
                let (body, param_type) = (terms.pop().ok_or("underflow")?, types.pop().ok_or("underflow")?);
                let t = Arc::new(Term::Lam { param_type, body });
                memo.push(t.clone());
                terms.push(t);
            }
            b'a' => {
                let (arg, func) = (terms.pop().ok_or("underflow")?, types.pop().ok_or("underflow")?);
                types.push(Arc::new(Type::App { func, arg }));
            }
            b'p' => {
                let (body, param_type) = (types.pop().ok_or("underflow")?, types.pop().ok_or("underflow")?);
                types.push(Arc::new(Type::Pi { param_type, body }));
            }
            _ => return Err("invalid RPN tag".into()),
        }
    }
    if terms.len() == 1 && types.is_empty() { Ok((*terms.pop().unwrap()).clone()) } else { Err("unbalanced RPN".into()) }
}

#[derive(Deserialize)]
enum LegacyTerm {
    Const(String),
    Var(u32),
    Lam { param_type: Arc<Type>, body: Arc<Term> },
    App { func: Arc<Term>, arg: Arc<Term> },
}

#[derive(Deserialize)]
#[serde(untagged)]
enum WireTermRepr { Compact(String), Legacy(LegacyTerm) }

impl Serialize for Term {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&encode_postfix_term(self))
    }
}

impl<'de> Deserialize<'de> for Term {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        match WireTermRepr::deserialize(deserializer)? {
            WireTermRepr::Compact(s) => decode_postfix_term(&s).map_err(de::Error::custom),
            WireTermRepr::Legacy(LegacyTerm::Const(c)) => Ok(Term::Const(c)),
            WireTermRepr::Legacy(LegacyTerm::Var(v)) => Ok(Term::Var(v)),
            WireTermRepr::Legacy(LegacyTerm::Lam { param_type, body }) => Ok(Term::Lam { param_type, body }),
            WireTermRepr::Legacy(LegacyTerm::App { func, arg }) => Ok(Term::App { func, arg }),
        }
    }
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Signature {
    pub families: HashMap<String, Kind>,
    pub terms: HashMap<String, Type>,
}

impl Signature {
    pub fn new() -> Self { Self::default() }
    pub fn add_family(&mut self, name: impl Into<String>, kind: Kind) { self.families.insert(name.into(), kind); }
    pub fn add_term(&mut self, name: impl Into<String>, ty: Type) { self.terms.insert(name.into(), ty); }
    pub fn lookup_family(&self, name: &str) -> Option<&Kind> { self.families.get(name) }
    pub fn lookup_term(&self, name: &str) -> Option<&Type> { self.terms.get(name) }
}
