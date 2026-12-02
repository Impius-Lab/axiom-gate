#![forbid(unsafe_code)]

use super::formatter::{collect_zero_field_variants, format_decl, format_decl_ctx};
use crate::parser::surface::{SurfaceDecl, SurfaceExpr, SurfacePattern};
use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap, HashSet};

/// Helper struct for Min-Priority Queue ordered by (Use-header priority, BLAKE3 digest)
#[derive(Clone)]
struct QueueEntry {
    is_use: bool,
    hash: [u8; 32],
    index: usize,
}

impl PartialEq for QueueEntry {
    fn eq(&self, other: &Self) -> bool {
        self.is_use == other.is_use && self.hash == other.hash && self.index == other.index
    }
}

impl Eq for QueueEntry {}

impl PartialOrd for QueueEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

// `Use` headers pop first (`true > false`), then smaller BLAKE3 hash first, then original index
impl Ord for QueueEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        self.is_use
            .cmp(&other.is_use)
            .then_with(|| other.hash.cmp(&self.hash))
            .then_with(|| other.index.cmp(&self.index))
    }
}

/// Computes the 256-bit BLAKE3 digest of a declaration's formatted CNF representation
pub fn compute_surface_decl_hash(decl: &SurfaceDecl) -> [u8; 32] {
    let mut s = String::new();
    format_decl(decl, &mut s, 0);
    *blake3::hash(s.as_bytes()).as_bytes()
}

pub(crate) fn compute_surface_decl_hash_ctx(
    decl: &SurfaceDecl,
    zero_field_variants: &HashSet<String>,
) -> [u8; 32] {
    let mut s = String::new();
    format_decl_ctx(decl, &mut s, 0, zero_field_variants);
    *blake3::hash(s.as_bytes()).as_bytes()
}

pub(crate) fn decl_kind_rank(decl: &SurfaceDecl) -> u8 {
    match decl {
        SurfaceDecl::Use { .. } => 0,
        SurfaceDecl::TypeDef { .. }
        | SurfaceDecl::EnumDef { .. }
        | SurfaceDecl::EffectDef { .. } => 1,
        SurfaceDecl::Func(_) => 2,
        SurfaceDecl::MutualBlock(_) => 3,
    }
}

/// Recursively normalizes internal declarations within mutual blocks
pub fn normalize_decl_for_hashing(decl: &SurfaceDecl) -> SurfaceDecl {
    let mut zf = HashSet::new();
    collect_zero_field_variants(std::slice::from_ref(decl), &mut zf);
    let mut type_ctx = crate::isomorphism::debruijn::LowerTypeCtx::default();
    crate::isomorphism::debruijn::collect_surface_type_ctx(std::slice::from_ref(decl), &mut type_ctx);
    normalize_decl_for_hashing_ctx(decl, &zf, &type_ctx)
}

pub(crate) fn normalize_decl_for_hashing_ctx(
    decl: &SurfaceDecl,
    zero_field_variants: &HashSet<String>,
    type_ctx: &crate::isomorphism::debruijn::LowerTypeCtx,
) -> SurfaceDecl {
    match decl {
        SurfaceDecl::MutualBlock(inner) => {
            let mut zf = zero_field_variants.clone();
            collect_zero_field_variants(inner, &mut zf);
            let mut sorted_inner: Vec<SurfaceDecl> = inner
                .iter()
                .map(|d| normalize_decl_for_hashing_ctx(d, &zf, type_ctx))
                .collect();
            sorted_inner.sort_by_key(|d| {
                (
                    decl_kind_rank(d),
                    crate::isomorphism::debruijn::compute_alpha_decl_hash(d, type_ctx, &zf),
                )
            });
            SurfaceDecl::MutualBlock(sorted_inner)
        }
        _ => decl.clone(),
    }
}

/// Extracts defined symbols and referenced symbols from a SurfaceDecl
pub fn extract_surface_symbols(decl: &SurfaceDecl) -> (HashSet<String>, HashSet<String>) {
    let mut defs = HashSet::new();
    let mut uses = HashSet::new();

    match decl {
        SurfaceDecl::Use { .. } => {}
        SurfaceDecl::Func(f) => {
            defs.insert(f.name.clone());
            let mut bound: Vec<String> = Vec::with_capacity(f.params.len());
            for p in &f.params {
                extract_type_identifiers(&p.ty, &mut uses);
                bound.push(p.name.clone());
            }
            extract_type_identifiers(&f.ret_type, &mut uses);
            for eff in &f.effects {
                if eff != "pure" {
                    uses.insert(eff.clone());
                }
            }
            for req in &f.requires {
                extract_expr_symbols(req, &mut bound, &mut uses);
            }
            bound.push("ret".to_string());
            for ens in &f.ensures {
                extract_expr_symbols(ens, &mut bound, &mut uses);
            }
            bound.pop();
            extract_expr_symbols(&f.body, &mut bound, &mut uses);
            for tp in &f.type_params {
                uses.remove(tp);
            }
        }
        SurfaceDecl::TypeDef {
            name,
            type_params,
            fields,
        } => {
            defs.insert(name.clone());
            for (_, fty) in fields {
                extract_type_identifiers(fty, &mut uses);
            }
            for tp in type_params {
                uses.remove(tp);
            }
        }
        SurfaceDecl::EnumDef {
            name,
            type_params,
            variants,
        } => {
            defs.insert(name.clone());
            for v in variants {
                defs.insert(v.name.clone());
                for (_, fty) in &v.fields {
                    extract_type_identifiers(fty, &mut uses);
                }
            }
            for tp in type_params {
                uses.remove(tp);
            }
        }
        SurfaceDecl::EffectDef { name, ops } => {
            defs.insert(name.clone());
            for (_, op_sig) in ops {
                extract_type_identifiers(op_sig, &mut uses);
            }
        }
        SurfaceDecl::MutualBlock(inner) => {
            for d in inner {
                let (d_defs, d_uses) = extract_surface_symbols(d);
                defs.extend(d_defs);
                uses.extend(d_uses);
            }
            // Symbols defined inside the mutual block are satisfied internally
            for d in &defs {
                uses.remove(d);
            }
        }
    }

    // A declaration referencing itself directly is recursion, not an external dependency
    for d in &defs {
        uses.remove(d);
    }

    (defs, uses)
}

fn extract_type_identifiers(ty: &str, uses: &mut HashSet<String>) {
    let mut current = String::new();
    let mut in_quotes = false;
    let mut escaped = false;
    for ch in ty.chars() {
        if in_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
            continue;
        }
        if ch == '"' {
            if is_potential_user_ident(&current) {
                uses.insert(current.clone());
            }
            current.clear();
            in_quotes = true;
            continue;
        }
        if ch.is_ascii_alphanumeric() || ch == '_' {
            current.push(ch);
        } else {
            if is_potential_user_ident(&current) {
                uses.insert(current.clone());
            }
            current.clear();
        }
    }
    if is_potential_user_ident(&current) {
        uses.insert(current);
    }
}

fn is_potential_user_ident(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    if s.chars().next().unwrap().is_ascii_digit() {
        return false;
    }
    !matches!(
        s,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "f32"
            | "f64"
            | "bool"
            | "unit"
            | "mut"
            | "Vec"
            | "Str"
            | "Cap"
    )
}

fn extract_expr_symbols(expr: &SurfaceExpr, bound: &mut Vec<String>, uses: &mut HashSet<String>) {
    match expr {
        SurfaceExpr::Var(name) => {
            if !bound.iter().any(|b| b == name) {
                uses.insert(name.clone());
            }
        }
        SurfaceExpr::Call {
            func,
            type_args,
            args,
        } => {
            if !bound.iter().any(|b| b == func) {
                uses.insert(func.clone());
            }
            for ta in type_args {
                extract_type_identifiers(ta, uses);
            }
            for a in args {
                extract_expr_symbols(a, bound, uses);
            }
        }
        SurfaceExpr::RecordConstruct {
            ctor,
            type_args,
            fields,
        } => {
            uses.insert(ctor.clone());
            for ta in type_args {
                extract_type_identifiers(ta, uses);
            }
            for (_, f_expr) in fields {
                extract_expr_symbols(f_expr, bound, uses);
            }
        }
        SurfaceExpr::Reuse { ctor, args, .. } => {
            uses.insert(ctor.clone());
            for a in args {
                extract_expr_symbols(a, bound, uses);
            }
        }
        SurfaceExpr::FieldAccess { target, .. } => {
            extract_expr_symbols(target, bound, uses);
        }
        SurfaceExpr::Let { name, val, body } => {
            extract_expr_symbols(val, bound, uses);
            bound.push(name.clone());
            extract_expr_symbols(body, bound, uses);
            bound.pop();
        }
        SurfaceExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            extract_expr_symbols(cond, bound, uses);
            extract_expr_symbols(then_branch, bound, uses);
            extract_expr_symbols(else_branch, bound, uses);
        }
        SurfaceExpr::Match { scrutinee, arms } => {
            extract_expr_symbols(scrutinee, bound, uses);
            for arm in arms {
                let prev_len = bound.len();
                match &arm.pattern {
                    SurfacePattern::Var(v) if v != "_" => {
                        bound.push(v.clone());
                    }
                    SurfacePattern::Record { ctor, fields } => {
                        uses.insert(ctor.clone());
                        for (_, binding) in fields {
                            if binding != "_" {
                                bound.push(binding.clone());
                            }
                        }
                    }
                    _ => {}
                }
                extract_expr_symbols(&arm.body, bound, uses);
                bound.truncate(prev_len);
            }
        }
        SurfaceExpr::Loop { init, cond, step } => {
            for (_, init_expr) in init {
                extract_expr_symbols(init_expr, bound, uses);
            }
            for (var_name, _) in init {
                bound.push(var_name.clone());
            }
            extract_expr_symbols(cond, bound, uses);
            extract_expr_symbols(step, bound, uses);
            for _ in init {
                bound.pop();
            }
        }
        SurfaceExpr::Binary { lhs, rhs, .. } => {
            extract_expr_symbols(lhs, bound, uses);
            extract_expr_symbols(rhs, bound, uses);
        }
        SurfaceExpr::Unary { expr, .. } | SurfaceExpr::Ret(expr) => {
            extract_expr_symbols(expr, bound, uses);
        }
        SurfaceExpr::Block(exprs) => {
            for e in exprs {
                extract_expr_symbols(e, bound, uses);
            }
        }
        SurfaceExpr::DialectOp { args, .. } => {
            for a in args {
                extract_expr_symbols(a, bound, uses);
            }
        }
        SurfaceExpr::LetMut { name, val, body } => {
            extract_expr_symbols(val, bound, uses);
            bound.push(name.clone());
            extract_expr_symbols(body, bound, uses);
            bound.pop();
        }
        SurfaceExpr::AssignMut { val, body, .. } => {
            extract_expr_symbols(val, bound, uses);
            extract_expr_symbols(body, bound, uses);
        }
        SurfaceExpr::RegionScope { body, .. } => {
            extract_expr_symbols(body, bound, uses);
        }
        SurfaceExpr::RegionAlloc { ctor, args, .. } => {
            uses.insert(ctor.clone());
            for a in args {
                extract_expr_symbols(a, bound, uses);
            }
        }
        SurfaceExpr::Dup(_)
        | SurfaceExpr::Drop(_)
        | SurfaceExpr::DropReuse(_)
        | SurfaceExpr::ConstU64(_)
        | SurfaceExpr::ConstI64(_)
        | SurfaceExpr::ConstF64(_)
        | SurfaceExpr::ConstBool(_)
        | SurfaceExpr::ConstUnit
        | SurfaceExpr::StringLit(_) => {}
    }
}

/// Idempotently sorts surface declarations into Canonical Normal Form (CNF) order for pretty-printing.
///
/// # Architectural Design Note (REV-COR-010)
/// This function is an idempotent formatting pass designed for CNF serialization (`format_cnf`).
/// To prevent pretty-printing or diagnostic tools from crashing on incomplete or cyclic code,
/// declarations trapped in cycles outside explicit `mutual` blocks are preserved and appended
/// deterministically ordered by their BLAKE3 hash. Strict rejection of forward references and
/// mutual cycles during compilation is enforced separately by `axiom_core::cnf::validate_declaration_order`.
pub fn sort_declarations_cnf(decls: &[SurfaceDecl]) -> Vec<SurfaceDecl> {
    let n = decls.len();
    if n == 0 {
        return Vec::new();
    }

    let mut zero_field_variants = HashSet::new();
    collect_zero_field_variants(decls, &mut zero_field_variants);
    let mut type_ctx = crate::isomorphism::debruijn::LowerTypeCtx::default();
    crate::isomorphism::debruijn::collect_surface_type_ctx(decls, &mut type_ctx);

    if n == 1 {
        return vec![normalize_decl_for_hashing_ctx(
            &decls[0],
            &zero_field_variants,
            &type_ctx,
        )];
    }

    let decls: Vec<SurfaceDecl> = decls
        .iter()
        .map(|d| normalize_decl_for_hashing_ctx(d, &zero_field_variants, &type_ctx))
        .collect();

    // 1. Symbol definitions to declaration indices (supports overloaded variant names across EnumDefs)
    let mut sym_to_decls: HashMap<String, Vec<usize>> = HashMap::new();
    let mut decl_symbols = Vec::with_capacity(n);
    let mut decl_hashes = Vec::with_capacity(n);

    for (i, d) in decls.iter().enumerate() {
        let (defs, uses) = extract_surface_symbols(d);
        for def in &defs {
            sym_to_decls.entry(def.clone()).or_default().push(i);
        }
        decl_symbols.push((defs, uses));
        decl_hashes.push(compute_surface_decl_hash_ctx(d, &zero_field_variants));
    }

    // 2. Build dependency DAG: edges[u] contains v where v depends on u (u must precede v)
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_degree: Vec<usize> = vec![0; n];

    for (v_idx, (_, uses)) in decl_symbols.iter().enumerate() {
        let mut dep_u_set = HashSet::new();
        for u_sym in uses {
            if let Some(u_indices) = sym_to_decls.get(u_sym) {
                for &u_idx in u_indices {
                    if u_idx != v_idx {
                        dep_u_set.insert(u_idx);
                    }
                }
            }
        }
        for &u_idx in &dep_u_set {
            edges[u_idx].push(v_idx);
            in_degree[v_idx] += 1;
        }
    }

    // 3. Kahn's Algorithm with Min-Priority Queue ordered by (is_use, BLAKE3 hash)
    let mut heap = BinaryHeap::new();
    for (i, &deg) in in_degree.iter().enumerate() {
        if deg == 0 {
            heap.push(QueueEntry {
                is_use: matches!(decls[i], SurfaceDecl::Use { .. }),
                hash: decl_hashes[i],
                index: i,
            });
        }
    }

    let mut result_indices = Vec::with_capacity(n);
    while let Some(QueueEntry { index: u, .. }) = heap.pop() {
        result_indices.push(u);
        for &v in &edges[u] {
            in_degree[v] -= 1;
            if in_degree[v] == 0 {
                heap.push(QueueEntry {
                    is_use: matches!(decls[v], SurfaceDecl::Use { .. }),
                    hash: decl_hashes[v],
                    index: v,
                });
            }
        }
    }

    // 4. Handle any cycles outside mutual blocks gracefully to prevent dropping declarations.
    // Note (REV-COR-010): As an idempotent formatting pass, sort_declarations_cnf never returns an Err.
    // It appends remaining cycle-trapped declarations ordered by hash so format_cnf remains total.
    // Strict cycle rejection is enforced downstream by validate_declaration_order.
    if result_indices.len() < n {
        let visited: HashSet<usize> = result_indices.iter().copied().collect();
        let mut remaining: Vec<usize> = (0..n).filter(|idx| !visited.contains(idx)).collect();
        remaining.sort_by_key(|&idx| decl_hashes[idx]);
        result_indices.extend(remaining);
    }

    result_indices.into_iter().map(|i| decls[i].clone()).collect()
}
