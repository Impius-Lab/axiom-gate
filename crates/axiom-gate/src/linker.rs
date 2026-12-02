#![forbid(unsafe_code)]

//! Topological `use <module>` Linker, Perceus Pre-Check & Typed Wasm32-WASI Marshaling
//! for AXIOM Gate (`crates/axiom-gate`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use axiom_codec::cnf_format::top_sort::extract_surface_symbols;
use axiom_codec::cnf_format::{format_cnf, sort_declarations_cnf};
use axiom_codec::parser::{
    parse_surface, SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceModule, SurfacePattern,
    SurfaceVariant,
};
use axiom_codec::v70::{
    is_str_type, parse_cap_type, parse_vec_type, type_uses_v70_features,
    wasi_intrinsic_required_effect, V70_CANONICAL_CAPABILITIES,
};
use axiom_codec::wire::{WireDecl, WireExpr, WireModule};
use axiom_ffi::{FfiValue, SandboxedInstance, WasmVal};
use axiom_mlir::passes::wire_to_axiom::parse_slice_type;

use crate::error::{GateError, ERR_GATE_EXECUTION_ERROR};

pub const ERR_MODULE_DEPENDENCY_CYCLE: &str = "E0807_MODULE_DEPENDENCY_CYCLE";
pub const ERR_MODULE_NOT_FOUND: &str = "E0806_MODULE_NOT_FOUND";
pub const ERR_AMBIGUOUS_IMPORT: &str = "E0808_AMBIGUOUS_IMPORT";
pub const WASM_HOST_STRUCT_ARG_BASE: u32 = 196_608;
const MAX_WASM_COMPOSITE_DEPTH: usize = 64;
const MAX_DECODE_VEC_LEN: usize = 1_048_576;

/// Output of resolving and linking transitive `use <module>` imports.
#[derive(Debug, Clone)]
pub struct LinkedModuleGraph {
    pub entry_path: PathBuf,
    pub surface_module: SurfaceModule,
    pub cnf_source: String,
    pub imported_modules: Vec<String>,
    pub fn_aliases: HashMap<String, String>,
    pub graph_blake3_hex: String,
}

#[derive(Debug, Clone)]
struct LoadedUseDep {
    logical_name: String,
    raw_bytes: Vec<u8>,
    module: SurfaceModule,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UseVisitState {
    Visiting,
    Visited,
}

/// Locates the AXIOM repository workspace root starting from `hint` (falling back to CWD).
pub fn find_workspace_root(hint: &Path) -> PathBuf {
    let candidates = [
        if hint.is_dir() {
            Some(hint.to_path_buf())
        } else {
            hint.parent().map(Path::to_path_buf)
        },
        std::env::current_dir().ok(),
        std::env::current_exe()
            .ok()
            .and_then(|p| p.parent().map(Path::to_path_buf)),
    ];

    for start_opt in candidates.into_iter().flatten() {
        let mut cur = start_opt;
        loop {
            if cur.join("Cargo.toml").is_file()
                && (cur.join("crates").join("axiom-tcb").is_dir()
                    || cur.join("projects").join("axiom_std").is_dir())
            {
                return cur;
            }
            if !cur.pop() {
                break;
            }
        }
    }

    std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

fn find_nearest_axiom_project_dir(start_file: &Path) -> Option<PathBuf> {
    let start_dir = if start_file.is_dir() {
        start_file.to_path_buf()
    } else {
        start_file.parent()?.to_path_buf()
    };

    let mut cur = start_dir.clone();
    loop {
        if cur.join("axiom.toml").is_file() {
            return Some(cur);
        }
        if !cur.pop() {
            break;
        }
    }

    if matches!(
        start_dir.file_name().and_then(|s| s.to_str()),
        Some("src" | "tests")
    ) {
        start_dir.parent().map(Path::to_path_buf)
    } else {
        Some(start_dir)
    }
}

fn normalize_link_path_key(path: &Path) -> String {
    let resolved = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let s = resolved.to_string_lossy().replace('\\', "/");
    let stripped = s.strip_prefix("//?/").unwrap_or(&s).to_string();
    if cfg!(windows) {
        stripped.to_ascii_lowercase()
    } else {
        stripped
    }
}

fn is_valid_use_module_ident(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Discovers `<module>.axiom` across sibling, nearest `axiom.toml` project `src/`,
/// `extra_search_roots`, `projects/axiom_gate/src`, and `projects/axiom_std/src`.
pub fn discover_use_module_file(
    from_path: &Path,
    module_name: &str,
    extra_search_roots: &[PathBuf],
) -> Result<PathBuf, GateError> {
    let trimmed = module_name.trim();
    if !is_valid_use_module_ident(trimmed) {
        return Err(GateError::compile(
            ERR_MODULE_NOT_FOUND,
            format!("Invalid `use` module identifier '{trimmed}'"),
        ));
    }

    let base_dir = if from_path.is_dir() {
        from_path.to_path_buf()
    } else {
        from_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."))
    };
    let workspace_root = find_workspace_root(from_path);

    let mut candidates: Vec<PathBuf> = vec![
        base_dir.join(format!("{trimmed}.axiom")),
        base_dir.join(trimmed).join("src").join("lib.axiom"),
        base_dir.join(trimmed).join("lib.axiom"),
    ];
    for root in extra_search_roots {
        candidates.push(root.join(format!("{trimmed}.axiom")));
        candidates.push(root.join("src").join(format!("{trimmed}.axiom")));
        candidates.push(root.join("projects").join("axiom_gate").join("src").join(format!("{trimmed}.axiom")));
        candidates.push(root.join("projects").join("axiom_std").join("src").join(format!("{trimmed}.axiom")));
    }
    if let Some(proj_dir) = find_nearest_axiom_project_dir(from_path) {
        candidates.push(proj_dir.join("src").join(format!("{trimmed}.axiom")));
        candidates.push(proj_dir.join(format!("{trimmed}.axiom")));
        let proj_src_lib = proj_dir.join("src").join("lib.axiom");
        if proj_src_lib.is_file()
            && normalize_link_path_key(&proj_src_lib) != normalize_link_path_key(from_path)
        {
            let dir_matches = proj_dir
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(|n| n.replace('-', "_") == trimmed);
            let header_matches = fs::read_to_string(&proj_src_lib).ok().is_some_and(|src| {
                src.lines().any(|ln| {
                    let clean = ln.split("//").next().unwrap_or("").trim();
                    clean == format!("mod {trimmed}")
                })
            });
            if dir_matches || header_matches {
                candidates.push(proj_src_lib);
            }
        }
    }
    candidates.push(
        workspace_root
            .join("projects")
            .join("axiom_gate")
            .join("src")
            .join(format!("{trimmed}.axiom")),
    );
    candidates.push(
        workspace_root
            .join("projects")
            .join(trimmed)
            .join("src")
            .join("lib.axiom"),
    );
    candidates.push(
        workspace_root
            .join("projects")
            .join(trimmed)
            .join(format!("{trimmed}.axiom")),
    );
    candidates.push(
        workspace_root
            .join("projects")
            .join("axiom_std")
            .join("src")
            .join(format!("{trimmed}.axiom")),
    );
    candidates.push(workspace_root.join("src").join(format!("{trimmed}.axiom")));

    for cand in &candidates {
        if cand.is_file() {
            return Ok(cand.clone());
        }
    }

    Err(GateError::compile(
        ERR_MODULE_NOT_FOUND,
        format!(
            "Cannot resolve `use {trimmed}` from '{}' (searched sibling, project src/, axiom_gate/src/, and axiom_std/src/)",
            from_path.display()
        ),
    ))
}

fn collect_use_decl_names(decls: &[SurfaceDecl]) -> Vec<String> {
    let mut out = Vec::new();
    for d in decls {
        if let SurfaceDecl::Use { module } = d {
            if !out.contains(module) {
                out.push(module.clone());
            }
        }
    }
    out
}

fn dfs_load_use_deps(
    current_path: &Path,
    current_mod: &SurfaceModule,
    extra_search_roots: &[PathBuf],
    states: &mut HashMap<String, UseVisitState>,
    active_stack: &mut Vec<(String, String)>,
    topo_out: &mut Vec<LoadedUseDep>,
) -> Result<(), GateError> {
    let use_mods = collect_use_decl_names(&current_mod.decls);
    for dep_name in use_mods {
        if let Some(pos) = active_stack.iter().position(|(m, _)| m == &dep_name) {
            let mut chain: Vec<String> = active_stack[pos..]
                .iter()
                .map(|(m, _)| m.clone())
                .collect();
            chain.push(dep_name.clone());
            return Err(GateError::compile(
                ERR_MODULE_DEPENDENCY_CYCLE,
                format!("Cyclic `use` module dependency detected: {}", chain.join(" -> ")),
            ));
        }

        let dep_path = discover_use_module_file(current_path, &dep_name, extra_search_roots)?;
        let dep_key = normalize_link_path_key(&dep_path);

        match states.get(&dep_key).copied() {
            Some(UseVisitState::Visiting) => {
                let pos = active_stack
                    .iter()
                    .position(|(_, k)| k == &dep_key)
                    .unwrap_or(0);
                let mut chain: Vec<String> = active_stack[pos..]
                    .iter()
                    .map(|(m, _)| m.clone())
                    .collect();
                chain.push(dep_name.clone());
                return Err(GateError::compile(
                    ERR_MODULE_DEPENDENCY_CYCLE,
                    format!("Cyclic `use` module dependency detected: {}", chain.join(" -> ")),
                ));
            }
            Some(UseVisitState::Visited) => continue,
            None => {}
        }

        let raw_bytes = fs::read(&dep_path).map_err(|e| {
            GateError::compile(
                "E0101_FILE_READ_ERROR",
                format!("Failed reading imported module '{}': {e}", dep_path.display()),
            )
        })?;
        let text = String::from_utf8(raw_bytes.clone()).map_err(|e| {
            GateError::compile(
                "E0101_UTF8_ERROR",
                format!("Invalid UTF-8 in imported module '{}': {e}", dep_path.display()),
            )
        })?;
        let parsed = parse_surface(&text).map_err(|diag| {
            GateError::compile(
                diag.error_code.clone(),
                format!("Parse error in imported module '{}': {diag}", dep_path.display()),
            )
        })?;

        states.insert(dep_key.clone(), UseVisitState::Visiting);
        active_stack.push((dep_name.clone(), dep_key.clone()));

        dfs_load_use_deps(
            &dep_path,
            &parsed,
            extra_search_roots,
            states,
            active_stack,
            topo_out,
        )?;

        active_stack.pop();
        states.insert(dep_key, UseVisitState::Visited);

        topo_out.push(LoadedUseDep {
            logical_name: dep_name,
            raw_bytes,
            module: parsed,
        });
    }
    Ok(())
}

fn collect_decl_func_names(decls: &[SurfaceDecl], out: &mut HashSet<String>) {
    for d in decls {
        match d {
            SurfaceDecl::Func(f) => {
                out.insert(f.name.clone());
            }
            SurfaceDecl::MutualBlock(inner) => collect_decl_func_names(inner, out),
            _ => {}
        }
    }
}

fn rewrite_calls_in_expr(
    expr: &mut SurfaceExpr,
    bound: &mut Vec<String>,
    call_map: &HashMap<String, String>,
    ambiguous_unqualified: &HashMap<String, Vec<String>>,
) -> Result<(), GateError> {
    match expr {
        SurfaceExpr::Call { func, args, .. } => {
            if !bound.iter().any(|b| b == func) {
                if let Some(mods) = ambiguous_unqualified.get(func.as_str()) {
                    return Err(GateError::compile(
                        ERR_AMBIGUOUS_IMPORT,
                        format!(
                            "Unqualified call to '{func}' is ambiguous across imported modules [{}]; qualify as `{}__{func}`",
                            mods.join(", "),
                            mods[0]
                        ),
                    ));
                }
                if let Some(mapped) = call_map.get(func.as_str()) {
                    *func = mapped.clone();
                }
            }
            for a in args {
                rewrite_calls_in_expr(a, bound, call_map, ambiguous_unqualified)?;
            }
        }
        SurfaceExpr::Let { name, val, body } | SurfaceExpr::LetMut { name, val, body } => {
            rewrite_calls_in_expr(val, bound, call_map, ambiguous_unqualified)?;
            bound.push(name.clone());
            rewrite_calls_in_expr(body, bound, call_map, ambiguous_unqualified)?;
            bound.pop();
        }
        SurfaceExpr::AssignMut { val, body, .. } => {
            rewrite_calls_in_expr(val, bound, call_map, ambiguous_unqualified)?;
            rewrite_calls_in_expr(body, bound, call_map, ambiguous_unqualified)?;
        }
        SurfaceExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_calls_in_expr(cond, bound, call_map, ambiguous_unqualified)?;
            rewrite_calls_in_expr(then_branch, bound, call_map, ambiguous_unqualified)?;
            rewrite_calls_in_expr(else_branch, bound, call_map, ambiguous_unqualified)?;
        }
        SurfaceExpr::Match { scrutinee, arms } => {
            rewrite_calls_in_expr(scrutinee, bound, call_map, ambiguous_unqualified)?;
            for arm in arms {
                let prev = bound.len();
                match &arm.pattern {
                    SurfacePattern::Var(v) if v != "_" => bound.push(v.clone()),
                    SurfacePattern::Record { fields, .. } => {
                        for (_, b) in fields {
                            if b != "_" {
                                bound.push(b.clone());
                            }
                        }
                    }
                    _ => {}
                }
                rewrite_calls_in_expr(&mut arm.body, bound, call_map, ambiguous_unqualified)?;
                bound.truncate(prev);
            }
        }
        SurfaceExpr::Loop { init, cond, step } => {
            for (_, ie) in init.iter_mut() {
                rewrite_calls_in_expr(ie, bound, call_map, ambiguous_unqualified)?;
            }
            let prev = bound.len();
            for (v, _) in init.iter() {
                bound.push(v.clone());
            }
            rewrite_calls_in_expr(cond, bound, call_map, ambiguous_unqualified)?;
            rewrite_calls_in_expr(step, bound, call_map, ambiguous_unqualified)?;
            bound.truncate(prev);
        }
        SurfaceExpr::RecordConstruct { fields, .. } => {
            for (_, v) in fields {
                rewrite_calls_in_expr(v, bound, call_map, ambiguous_unqualified)?;
            }
        }
        SurfaceExpr::Binary { lhs, rhs, .. } => {
            rewrite_calls_in_expr(lhs, bound, call_map, ambiguous_unqualified)?;
            rewrite_calls_in_expr(rhs, bound, call_map, ambiguous_unqualified)?;
        }
        SurfaceExpr::Unary { expr: inner, .. }
        | SurfaceExpr::FieldAccess { target: inner, .. }
        | SurfaceExpr::Ret(inner)
        | SurfaceExpr::RegionScope { body: inner, .. } => {
            rewrite_calls_in_expr(inner, bound, call_map, ambiguous_unqualified)?;
        }
        SurfaceExpr::Block(items)
        | SurfaceExpr::DialectOp { args: items, .. }
        | SurfaceExpr::Reuse { args: items, .. }
        | SurfaceExpr::RegionAlloc { args: items, .. } => {
            for item in items {
                rewrite_calls_in_expr(item, bound, call_map, ambiguous_unqualified)?;
            }
        }
        SurfaceExpr::Var(_)
        | SurfaceExpr::Dup(_)
        | SurfaceExpr::Drop(_)
        | SurfaceExpr::DropReuse(_)
        | SurfaceExpr::ConstU64(_)
        | SurfaceExpr::ConstI64(_)
        | SurfaceExpr::ConstF64(_)
        | SurfaceExpr::ConstBool(_)
        | SurfaceExpr::ConstUnit
        | SurfaceExpr::StringLit(_) => {}
    }
    Ok(())
}

fn rewrite_calls_in_func(
    func: &mut SurfaceFunc,
    call_map: &HashMap<String, String>,
    ambiguous_unqualified: &HashMap<String, Vec<String>>,
) -> Result<(), GateError> {
    let mut bound: Vec<String> = func.params.iter().map(|p| p.name.clone()).collect();
    for req in &mut func.requires {
        rewrite_calls_in_expr(req, &mut bound, call_map, ambiguous_unqualified)?;
    }
    bound.push("ret".to_string());
    for ens in &mut func.ensures {
        rewrite_calls_in_expr(ens, &mut bound, call_map, ambiguous_unqualified)?;
    }
    bound.pop();
    rewrite_calls_in_expr(&mut func.body, &mut bound, call_map, ambiguous_unqualified)?;
    Ok(())
}

fn rewrite_calls_in_decl(
    decl: &mut SurfaceDecl,
    call_map: &HashMap<String, String>,
    ambiguous_unqualified: &HashMap<String, Vec<String>>,
) -> Result<(), GateError> {
    match decl {
        SurfaceDecl::Func(f) => rewrite_calls_in_func(f, call_map, ambiguous_unqualified),
        SurfaceDecl::MutualBlock(inner) => {
            for sub in inner {
                rewrite_calls_in_decl(sub, call_map, ambiguous_unqualified)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn rename_defined_funcs_in_decl(decl: &mut SurfaceDecl, rename_map: &HashMap<String, String>) {
    match decl {
        SurfaceDecl::Func(f) => {
            if let Some(new_name) = rename_map.get(&f.name) {
                f.name = new_name.clone();
            }
        }
        SurfaceDecl::MutualBlock(inner) => {
            for sub in inner {
                rename_defined_funcs_in_decl(sub, rename_map);
            }
        }
        _ => {}
    }
}

fn decl_type_name(decl: &SurfaceDecl) -> Option<&str> {
    match decl {
        SurfaceDecl::TypeDef { name, .. } | SurfaceDecl::EnumDef { name, .. } => {
            Some(name.as_str())
        }
        _ => None,
    }
}

/// Resolves and links all transitive `use <module>` imports starting from `entry_path`.
pub fn resolve_and_link_use_imports(
    entry_path: &Path,
    extra_root_fns: &[String],
    extra_search_roots: &[PathBuf],
) -> Result<LinkedModuleGraph, GateError> {
    let raw_bytes = fs::read(entry_path).map_err(|e| {
        GateError::compile(
            "E0101_FILE_READ_ERROR",
            format!("Failed reading '{}': {e}", entry_path.display()),
        )
    })?;
    let source = String::from_utf8(raw_bytes.clone()).map_err(|e| {
        GateError::compile(
            "E0101_UTF8_ERROR",
            format!("Invalid UTF-8 in '{}': {e}", entry_path.display()),
        )
    })?;
    let entry_mod = parse_surface(&source).map_err(|diag| {
        GateError::compile(
            diag.error_code.clone(),
            format!("Failed parsing '{}': {diag}", entry_path.display()),
        )
    })?;

    let has_use = entry_mod
        .decls
        .iter()
        .any(|d| matches!(d, SurfaceDecl::Use { .. }));

    if !has_use {
        let cnf_source = format_cnf(&entry_mod);
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"AXIOM_V50_MODULE_GRAPH:");
        hasher.update(&raw_bytes);
        let graph_blake3_hex = hasher.finalize().to_hex().to_string();
        return Ok(LinkedModuleGraph {
            entry_path: entry_path.to_path_buf(),
            surface_module: entry_mod,
            cnf_source,
            imported_modules: Vec::new(),
            fn_aliases: HashMap::new(),
            graph_blake3_hex,
        });
    }

    let mut states: HashMap<String, UseVisitState> = HashMap::new();
    let mut active_stack: Vec<(String, String)> = Vec::new();
    let entry_key = normalize_link_path_key(entry_path);
    if entry_path.is_file() {
        states.insert(entry_key.clone(), UseVisitState::Visiting);
    }
    active_stack.push((entry_mod.name.clone(), entry_key.clone()));

    let mut topo_deps: Vec<LoadedUseDep> = Vec::new();
    dfs_load_use_deps(
        entry_path,
        &entry_mod,
        extra_search_roots,
        &mut states,
        &mut active_stack,
        &mut topo_deps,
    )?;
    active_stack.pop();
    if entry_path.is_file() {
        states.insert(entry_key, UseVisitState::Visited);
    }

    let mut graph_hasher = blake3::Hasher::new();
    graph_hasher.update(b"AXIOM_V50_MODULE_GRAPH:");
    for dep in &topo_deps {
        graph_hasher.update(dep.logical_name.as_bytes());
        graph_hasher.update(b":");
        graph_hasher.update(&dep.raw_bytes);
        graph_hasher.update(b"\n");
    }
    graph_hasher.update(&raw_bytes);
    let graph_blake3_hex = graph_hasher.finalize().to_hex().to_string();

    let imported_modules: Vec<String> = topo_deps.iter().map(|d| d.logical_name.clone()).collect();

    let mut local_fn_names = HashSet::new();
    collect_decl_func_names(&entry_mod.decls, &mut local_fn_names);

    let mut providers_by_fn: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for dep in &topo_deps {
        let mut dep_fns = HashSet::new();
        collect_decl_func_names(&dep.module.decls, &mut dep_fns);
        for fn_name in dep_fns {
            providers_by_fn
                .entry(fn_name)
                .or_default()
                .push(dep.logical_name.clone());
        }
    }

    let mut global_fn_aliases: HashMap<String, String> = HashMap::new();
    let mut ambiguous_unqualified: HashMap<String, Vec<String>> = HashMap::new();
    for (fn_name, mods) in &providers_by_fn {
        let collides = mods.len() > 1 || local_fn_names.contains(fn_name);
        if !collides {
            let only_mod = &mods[0];
            global_fn_aliases.insert(format!("{only_mod}__{fn_name}"), fn_name.clone());
            for dep in &topo_deps {
                if &dep.logical_name == only_mod && dep.module.name != *only_mod {
                    global_fn_aliases
                        .insert(format!("{}__{fn_name}", dep.module.name), fn_name.clone());
                }
            }
        } else {
            for m in mods {
                let q = format!("{m}__{fn_name}");
                global_fn_aliases.insert(q.clone(), q);
            }
            if !local_fn_names.contains(fn_name) && mods.len() > 1 {
                ambiguous_unqualified.insert(fn_name.clone(), mods.clone());
            }
        }
    }

    let mut candidate_dep_decls: Vec<(String, SurfaceDecl)> = Vec::new();
    let mut seen_type_decls: HashMap<String, SurfaceDecl> = HashMap::new();
    for d in &entry_mod.decls {
        if let Some(tname) = decl_type_name(d) {
            seen_type_decls.insert(tname.to_string(), d.clone());
        }
    }

    for dep in &topo_deps {
        let mut dep_fns = HashSet::new();
        collect_decl_func_names(&dep.module.decls, &mut dep_fns);

        let mut local_rename: HashMap<String, String> = HashMap::new();
        let mut dep_call_map = global_fn_aliases.clone();
        for fn_name in &dep_fns {
            let mods = providers_by_fn.get(fn_name).map(Vec::len).unwrap_or(0);
            if mods > 1 || local_fn_names.contains(fn_name) {
                let q = format!("{}__{fn_name}", dep.logical_name);
                local_rename.insert(fn_name.clone(), q.clone());
                dep_call_map.insert(fn_name.clone(), q);
            }
        }

        let empty_ambig = HashMap::new();
        for raw_decl in &dep.module.decls {
            if matches!(raw_decl, SurfaceDecl::Use { .. }) {
                continue;
            }
            if let Some(tname) = decl_type_name(raw_decl) {
                if seen_type_decls.contains_key(tname) {
                    continue;
                }
                seen_type_decls.insert(tname.to_string(), raw_decl.clone());
            }

            let mut transformed = raw_decl.clone();
            rename_defined_funcs_in_decl(&mut transformed, &local_rename);
            rewrite_calls_in_decl(&mut transformed, &dep_call_map, &empty_ambig)?;
            candidate_dep_decls.push((dep.logical_name.clone(), transformed));
        }
    }

    let mut root_decls: Vec<SurfaceDecl> = Vec::with_capacity(entry_mod.decls.len());
    for raw_decl in &entry_mod.decls {
        if matches!(raw_decl, SurfaceDecl::Use { .. }) {
            continue;
        }
        let mut d = raw_decl.clone();
        rewrite_calls_in_decl(&mut d, &global_fn_aliases, &ambiguous_unqualified)?;
        root_decls.push(d);
    }

    let mut needed_symbols: HashSet<String> = HashSet::new();
    let mut provided_symbols: HashSet<String> = HashSet::new();
    for rd in &root_decls {
        let (defs, uses) = extract_surface_symbols(rd);
        provided_symbols.extend(defs);
        needed_symbols.extend(uses);
    }
    for extra_fn in extra_root_fns {
        let resolved = global_fn_aliases
            .get(extra_fn)
            .cloned()
            .unwrap_or_else(|| extra_fn.clone());
        needed_symbols.insert(resolved);
    }

    let dep_sym_table: Vec<(HashSet<String>, HashSet<String>, HashSet<String>)> =
        candidate_dep_decls
            .iter()
            .map(|(_, d)| {
                let (defs, uses) = extract_surface_symbols(d);
                let mut primary_defs = HashSet::new();
                match d {
                    SurfaceDecl::Func(f) => {
                        primary_defs.insert(f.name.clone());
                    }
                    SurfaceDecl::TypeDef { name, .. }
                    | SurfaceDecl::EnumDef { name, .. }
                    | SurfaceDecl::EffectDef { name, .. } => {
                        primary_defs.insert(name.clone());
                    }
                    SurfaceDecl::MutualBlock(inner) => {
                        for sub in inner {
                            if let Some(nm) = sub.name() {
                                primary_defs.insert(nm.to_string());
                            }
                        }
                    }
                    SurfaceDecl::Use { .. } => {}
                }
                (primary_defs, defs, uses)
            })
            .collect();

    let mut selected_dep_indices: BTreeSet<usize> = BTreeSet::new();
    for (idx, (mod_name, _)) in candidate_dep_decls.iter().enumerate() {
        if mod_name != "axiom_std"
            && mod_name != "std_generic"
            && mod_name != "std_str"
            && mod_name != "std_io"
            && mod_name != "std_vec"
        {
            selected_dep_indices.insert(idx);
            let (_, ref defs, ref uses) = dep_sym_table[idx];
            provided_symbols.extend(defs.iter().cloned());
            needed_symbols.extend(uses.iter().cloned());
        }
    }

    loop {
        let mut progressed = false;
        let mut primary_changed = true;
        while primary_changed {
            primary_changed = false;
            for (idx, (primary_defs, defs, uses)) in dep_sym_table.iter().enumerate() {
                if selected_dep_indices.contains(&idx) {
                    continue;
                }
                if primary_defs.iter().any(|p| needed_symbols.contains(p)) {
                    selected_dep_indices.insert(idx);
                    provided_symbols.extend(defs.iter().cloned());
                    for u in uses {
                        needed_symbols.insert(u.clone());
                    }
                    primary_changed = true;
                    progressed = true;
                }
            }
        }
        for (idx, (_, defs, uses)) in dep_sym_table.iter().enumerate() {
            if selected_dep_indices.contains(&idx) {
                continue;
            }
            if defs
                .iter()
                .any(|def_sym| needed_symbols.contains(def_sym) && !provided_symbols.contains(def_sym))
            {
                selected_dep_indices.insert(idx);
                provided_symbols.extend(defs.iter().cloned());
                for u in uses {
                    needed_symbols.insert(u.clone());
                }
                progressed = true;
                break;
            }
        }
        if !progressed {
            break;
        }
    }

    let mut merged_decls: Vec<SurfaceDecl> =
        Vec::with_capacity(selected_dep_indices.len() + root_decls.len());
    for idx in selected_dep_indices {
        merged_decls.push(candidate_dep_decls[idx].1.clone());
    }
    merged_decls.extend(root_decls);

    let sorted_decls = sort_declarations_cnf(&merged_decls);
    let linked_module = SurfaceModule {
        name: entry_mod.name,
        decls: sorted_decls,
    };
    let cnf_source = format_cnf(&linked_module);

    Ok(LinkedModuleGraph {
        entry_path: entry_path.to_path_buf(),
        surface_module: linked_module,
        cnf_source,
        imported_modules,
        fn_aliases: global_fn_aliases,
        graph_blake3_hex,
    })
}

/// Runs Perceus MVS exclusivity, FBIP reuse, and region escape checks on `wire_module`.
pub fn validate_perceus_memory_pre_opt(module: &WireModule) -> Result<(), GateError> {
    let non_extern_decls: Vec<WireDecl> = module
        .decls
        .iter()
        .filter(|d| match d {
            WireDecl::Func(f) => !axiom_verify::is_extern_import_func(f),
            _ => true,
        })
        .cloned()
        .collect();
    let mut working = WireModule {
        hash: module.hash,
        decls: non_extern_decls,
    };
    axiom_perceus::run_memory_passes(&mut working)
        .map(|_| ())
        .map_err(|e| GateError::compile("E0400_MEMORY_CHECK_ERROR", e.to_string()))
}

fn collect_wasi_effects_in_expr(expr: &WireExpr, out: &mut BTreeSet<String>) {
    match expr {
        WireExpr::Call(name, args) => {
            let base = name.split("__inst__").next().unwrap_or(name.as_str()).trim();
            if let Some(eff) = wasi_intrinsic_required_effect(base) {
                out.insert(eff.to_string());
            }
            for a in args {
                collect_wasi_effects_in_expr(a, out);
            }
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            collect_wasi_effects_in_expr(v, out);
            collect_wasi_effects_in_expr(b, out);
        }
        WireExpr::Gamma(c, t, e) => {
            collect_wasi_effects_in_expr(c, out);
            collect_wasi_effects_in_expr(t, out);
            collect_wasi_effects_in_expr(e, out);
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            collect_wasi_effects_in_expr(l, out);
            collect_wasi_effects_in_expr(r, out);
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => collect_wasi_effects_in_expr(inner, out),
        WireExpr::Block(stmts) => {
            for s in stmts {
                collect_wasi_effects_in_expr(s, out);
            }
        }
        WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args)
        | WireExpr::DialectOp { args, .. } => {
            for a in args {
                collect_wasi_effects_in_expr(a, out);
            }
        }
        WireExpr::Var(_)
        | WireExpr::FreeVar(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstF64(_)
        | WireExpr::ConstBool(_)
        | WireExpr::ConstUnit
        | WireExpr::StringLit(_)
        | WireExpr::DropReuse(_)
        | WireExpr::Dup(_)
        | WireExpr::Drop(_) => {}
    }
}

/// Collects all canonical WASI 0.2 capabilities declared or invoked by `wire_module`.
pub fn collect_observed_wasi_effects(wire_module: &WireModule) -> Vec<String> {
    let mut caps = BTreeSet::new();
    for decl in &wire_module.decls {
        if let WireDecl::Func(f) = decl {
            for eff in &f.effects {
                let clean = eff.trim();
                if V70_CANONICAL_CAPABILITIES.contains(&clean) {
                    caps.insert(clean.to_string());
                }
            }
            for pty in &f.params {
                if let Some(cap) = parse_cap_type(pty) {
                    if V70_CANONICAL_CAPABILITIES.contains(&cap) {
                        caps.insert(cap.to_string());
                    }
                }
            }
            collect_wasi_effects_in_expr(&f.body, &mut caps);
        }
    }
    caps.into_iter().collect()
}

/// Collects all non-pure, non-local-alloc capabilities required by `wire_module` for Tier 3 manifest signing.
pub fn collect_declared_capabilities(wire_module: &WireModule) -> Vec<String> {
    let mut caps = BTreeSet::new();
    for decl in &wire_module.decls {
        if let WireDecl::Func(f) = decl {
            for eff in &f.effects {
                let is_local_alloc = eff
                    .strip_prefix("alloc<")
                    .and_then(|s| s.strip_suffix('>'))
                    .map(|inner| {
                        !inner.is_empty()
                            && inner.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    })
                    .unwrap_or(false);
                if eff != "pure" && eff != "alloc" && eff != "fail" && !is_local_alloc {
                    caps.insert(eff.clone());
                }
            }
        }
    }
    for wasi_cap in collect_observed_wasi_effects(wire_module) {
        caps.insert(wasi_cap);
    }
    caps.into_iter().collect()
}

pub fn find_surface_func<'a>(decls: &'a [SurfaceDecl], name: &str) -> Option<&'a SurfaceFunc> {
    for d in decls {
        match d {
            SurfaceDecl::Func(f) if f.name == name => return Some(f),
            SurfaceDecl::MutualBlock(inner) => {
                if let Some(f) = find_surface_func(inner, name) {
                    return Some(f);
                }
            }
            _ => {}
        }
    }
    None
}

pub fn collect_surface_enums(decls: &[SurfaceDecl]) -> HashMap<String, Vec<SurfaceVariant>> {
    let mut out = HashMap::new();
    for d in decls {
        match d {
            SurfaceDecl::EnumDef { name, variants, .. } => {
                out.insert(name.clone(), variants.clone());
            }
            SurfaceDecl::MutualBlock(inner) => {
                out.extend(collect_surface_enums(inner));
            }
            _ => {}
        }
    }
    out
}

pub fn collect_wire_typedefs(wire_mod: &WireModule) -> HashMap<String, Vec<(String, String)>> {
    let mut out = HashMap::new();
    for d in &wire_mod.decls {
        if let WireDecl::TypeDef { name, fields } = d {
            out.insert(name.clone(), fields.clone());
        }
    }
    out
}

fn parse_u64_json_arg(val: &serde_json::Value, ctx: &str) -> Result<u64, GateError> {
    match val {
        serde_json::Value::Number(n) => n.as_u64().ok_or_else(|| {
            GateError::SchemaInvalid(format!("Expected unsigned integer for {ctx}, got {val}"))
        }),
        serde_json::Value::String(s) => {
            let t = s.trim();
            if let Some(hex_s) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                u64::from_str_radix(hex_s, 16)
            } else {
                t.parse::<u64>()
            }
            .map_err(|e| GateError::SchemaInvalid(format!("Invalid u64 for {ctx} ('{t}'): {e}")))
        }
        serde_json::Value::Bool(b) => Ok(u64::from(*b)),
        _ => Err(GateError::SchemaInvalid(format!(
            "Expected u64 for {ctx}, got {val}"
        ))),
    }
}

fn parse_i64_json_arg(val: &serde_json::Value, ctx: &str) -> Result<i64, GateError> {
    match val {
        serde_json::Value::Number(n) => n.as_i64().ok_or_else(|| {
            GateError::SchemaInvalid(format!("Expected signed integer for {ctx}, got {val}"))
        }),
        serde_json::Value::String(s) => s
            .trim()
            .parse::<i64>()
            .map_err(|e| GateError::SchemaInvalid(format!("Invalid i64 for {ctx} ('{s}'): {e}"))),
        serde_json::Value::Bool(b) => Ok(i64::from(*b)),
        _ => Err(GateError::SchemaInvalid(format!(
            "Expected i64 for {ctx}, got {val}"
        ))),
    }
}

fn parse_f64_json_arg(val: &serde_json::Value, ctx: &str) -> Result<f64, GateError> {
    let f = match val {
        serde_json::Value::Number(n) => n.as_f64().ok_or_else(|| {
            GateError::SchemaInvalid(format!("Expected float for {ctx}, got {val}"))
        })?,
        serde_json::Value::String(s) => s
            .trim()
            .parse::<f64>()
            .map_err(|e| GateError::SchemaInvalid(format!("Invalid float for {ctx} ('{s}'): {e}")))?,
        _ => {
            return Err(GateError::SchemaInvalid(format!(
                "Expected float for {ctx}, got {val}"
            )));
        }
    };
    if !f.is_finite() {
        return Err(GateError::SchemaInvalid(format!(
            "Non-finite float value rejected for {ctx}"
        )));
    }
    Ok(f)
}

fn parse_bool_json_arg(val: &serde_json::Value, ctx: &str) -> Result<bool, GateError> {
    match val {
        serde_json::Value::Bool(b) => Ok(*b),
        serde_json::Value::Number(n) => Ok(n.as_i64().unwrap_or(0) != 0),
        serde_json::Value::String(s) => match s.trim().to_ascii_lowercase().as_str() {
            "true" | "1" => Ok(true),
            "false" | "0" => Ok(false),
            other => Err(GateError::SchemaInvalid(format!(
                "Invalid bool for {ctx}: '{other}'"
            ))),
        },
        _ => Err(GateError::SchemaInvalid(format!(
            "Expected bool for {ctx}, got {val}"
        ))),
    }
}

fn normalize_composite_arg_json(
    val: &serde_json::Value,
    ty_name: &str,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
) -> Result<serde_json::Value, GateError> {
    let Some(variants) = enums.get(ty_name) else {
        if val.is_object() {
            return Ok(val.clone());
        }
        return Err(GateError::SchemaInvalid(format!(
            "Struct parameter of type '{ty_name}' requires a JSON object, got {val}"
        )));
    };

    if let Some(s) = val.as_str() {
        let clean = s.trim();
        if let Some((v_idx, v_def)) = variants.iter().enumerate().find(|(_, v)| {
            let base = v.name.split("__inst__").next().unwrap_or(&v.name);
            v.name == clean || base == clean
        }) {
            if !v_def.fields.is_empty() {
                return Err(GateError::SchemaInvalid(format!(
                    "Enum variant '{ty_name}::{clean}' requires payload fields"
                )));
            }
            let base = v_def.name.split("__inst__").next().unwrap_or(&v_def.name);
            return Ok(serde_json::json!({ "tag": v_idx, "variant": base }));
        }
    }

    let Some(obj) = val.as_object() else {
        return Err(GateError::SchemaInvalid(format!(
            "Enum '{ty_name}' expects variant string or JSON object, got {val}"
        )));
    };

    if obj.contains_key("variant") || obj.contains_key("tag") {
        let resolved_idx = if let Some(v_str) = obj.get("variant").and_then(|x| x.as_str()) {
            variants
                .iter()
                .position(|v| {
                    let base = v.name.split("__inst__").next().unwrap_or(&v.name);
                    v.name == v_str || base == v_str
                })
                .ok_or_else(|| {
                    GateError::SchemaInvalid(format!(
                        "Unknown variant '{v_str}' for enum '{ty_name}'"
                    ))
                })?
        } else if let Some(t_u) = obj.get("tag").and_then(|x| x.as_u64()) {
            let idx = t_u as usize;
            if idx >= variants.len() {
                return Err(GateError::SchemaInvalid(format!(
                    "Out-of-range variant tag {idx} for enum '{ty_name}'"
                )));
            }
            idx
        } else {
            return Err(GateError::SchemaInvalid(format!(
                "Malformed enum object for '{ty_name}': {val}"
            )));
        };

        let mut out = obj.clone();
        out.insert("tag".into(), serde_json::json!(resolved_idx));
        let base_vname = variants[resolved_idx]
            .name
            .split("__inst__")
            .next()
            .unwrap_or(&variants[resolved_idx].name);
        out.insert("variant".into(), serde_json::json!(base_vname));
        return Ok(serde_json::Value::Object(out));
    }

    if obj.len() == 1 {
        let (k, inner) = obj.iter().next().unwrap();
        if let Some((v_idx, v_def)) = variants.iter().enumerate().find(|(_, v)| {
            let base = v.name.split("__inst__").next().unwrap_or(&v.name);
            &v.name == k || base == k
        }) {
            let base = v_def.name.split("__inst__").next().unwrap_or(&v_def.name);
            let mut out = serde_json::Map::new();
            out.insert("tag".into(), serde_json::json!(v_idx));
            out.insert("variant".into(), serde_json::json!(base));
            if let Some(inner_obj) = inner.as_object() {
                for (fk, fv) in inner_obj {
                    out.insert(fk.clone(), fv.clone());
                }
            }
            return Ok(serde_json::Value::Object(out));
        }
    }

    Err(GateError::SchemaInvalid(format!(
        "Cannot match JSON object {val} to any variant of enum '{ty_name}'"
    )))
}

fn checked_narrow_u64<T>(val: u64, ty_label: &str, ctx: &str) -> Result<T, GateError>
where
    T: TryFrom<u64>,
{
    T::try_from(val).map_err(|_| {
        GateError::SchemaInvalid(format!(
            "Integer value {val} out of range for {ty_label} in {ctx}"
        ))
    })
}

fn checked_narrow_i64<T>(val: i64, ty_label: &str, ctx: &str) -> Result<T, GateError>
where
    T: TryFrom<i64>,
{
    T::try_from(val).map_err(|_| {
        GateError::SchemaInvalid(format!(
            "Integer value {val} out of range for {ty_label} in {ctx}"
        ))
    })
}

fn scalar_field_word_from_json(
    val: &serde_json::Value,
    fty: &str,
    ctx: &str,
) -> Result<u64, GateError> {
    match fty.trim() {
        "u8" => Ok(u64::from(checked_narrow_u64::<u8>(
            parse_u64_json_arg(val, ctx)?,
            "u8",
            ctx,
        )?)),
        "u16" => Ok(u64::from(checked_narrow_u64::<u16>(
            parse_u64_json_arg(val, ctx)?,
            "u16",
            ctx,
        )?)),
        "u32" => Ok(u64::from(checked_narrow_u64::<u32>(
            parse_u64_json_arg(val, ctx)?,
            "u32",
            ctx,
        )?)),
        "u64" => parse_u64_json_arg(val, ctx),
        "i8" => Ok(i64::from(checked_narrow_i64::<i8>(
            parse_i64_json_arg(val, ctx)?,
            "i8",
            ctx,
        )?) as u64),
        "i16" => Ok(i64::from(checked_narrow_i64::<i16>(
            parse_i64_json_arg(val, ctx)?,
            "i16",
            ctx,
        )?) as u64),
        "i32" => Ok(i64::from(checked_narrow_i64::<i32>(
            parse_i64_json_arg(val, ctx)?,
            "i32",
            ctx,
        )?) as u64),
        "i64" => Ok(parse_i64_json_arg(val, ctx)? as u64),
        "f64" => Ok(parse_f64_json_arg(val, ctx)?.to_bits()),
        "f32" => {
            let f = parse_f64_json_arg(val, ctx)? as f32;
            if !f.is_finite() {
                return Err(GateError::SchemaInvalid(format!(
                    "Float value overflows finite f32 range in {ctx}"
                )));
            }
            Ok(f.to_bits() as u64)
        }
        "bool" => Ok(u64::from(parse_bool_json_arg(val, ctx)?)),
        other => Err(GateError::SchemaInvalid(format!(
            "Unsupported scalar field type '{other}' in {ctx}"
        ))),
    }
}

fn default_zero_word_for_type(fty: &str) -> u64 {
    match fty.trim() {
        "f64" => 0.0_f64.to_bits(),
        "f32" => 0.0_f32.to_bits() as u64,
        _ => 0,
    }
}

fn call_wasm_v70_reset_if_present(inst: &mut SandboxedInstance) -> Result<(), GateError> {
    if inst.instance.get_func(&inst.store, "axiom_v70_reset").is_none() {
        return Ok(());
    }
    inst.invoke("axiom_v70_reset", &[], Some(1_000_000))
        .map_err(|e| GateError::sandbox(e.diagnostic_code(), format!("axiom_v70_reset failed: {e}")))?;
    Ok(())
}

fn call_wasm_helper_i64(
    inst: &mut SandboxedInstance,
    fn_name: &str,
    args: &[WasmVal],
) -> Result<i64, GateError> {
    let (outs, _) = inst
        .invoke(fn_name, args, Some(5_000_000))
        .map_err(|e| GateError::sandbox(e.diagnostic_code(), format!("Wasm helper '{fn_name}' failed: {e}")))?;
    match outs.first() {
        Some(WasmVal::I64(v)) => Ok(*v),
        Some(WasmVal::I32(v)) => Ok(*v as i64),
        other => Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Wasm helper '{fn_name}' returned unexpected value {other:?}"),
        )),
    }
}

fn call_wasm_helper_i32(
    inst: &mut SandboxedInstance,
    fn_name: &str,
    args: &[WasmVal],
) -> Result<i32, GateError> {
    let (outs, _) = inst
        .invoke(fn_name, args, Some(5_000_000))
        .map_err(|e| GateError::sandbox(e.diagnostic_code(), format!("Wasm helper '{fn_name}' failed: {e}")))?;
    match outs.first() {
        Some(WasmVal::I32(v)) => Ok(*v),
        Some(WasmVal::I64(v)) => Ok(*v as i32),
        other => Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Wasm helper '{fn_name}' returned unexpected value {other:?}"),
        )),
    }
}

fn alloc_wasm_str_arg(inst: &mut SandboxedInstance, text: &str) -> Result<i64, GateError> {
    let bytes = text.as_bytes();
    let handle = call_wasm_helper_i64(inst, "axiom_str_alloc", &[WasmVal::I64(bytes.len() as i64)])?;
    if !bytes.is_empty() {
        let ptr = call_wasm_helper_i32(inst, "axiom_str_ptr", &[WasmVal::I64(handle)])?;
        if ptr < 0 {
            return Err(GateError::sandbox(
                ERR_GATE_EXECUTION_ERROR,
                format!("Negative guest string pointer {ptr}"),
            ));
        }
        let mem = inst.memory().ok_or_else(|| {
            GateError::sandbox(
                ERR_GATE_EXECUTION_ERROR,
                "Wasm module does not export linear memory for Str marshaling",
            )
        })?;
        mem.write_bytes(&mut inst.store, ptr as u32, bytes)
            .map_err(|e| GateError::sandbox(ERR_GATE_EXECUTION_ERROR, format!("Wasm Str write failed: {e}")))?;
    }
    Ok(handle)
}

fn decode_wasm_str_handle(inst: &mut SandboxedInstance, handle: i64) -> Result<String, GateError> {
    let len_i64 = call_wasm_helper_i64(inst, "axiom_str_len", &[WasmVal::I64(handle)])?;
    if len_i64 < 0 {
        return Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Negative guest Str length {len_i64}"),
        ));
    }
    let len = len_i64 as usize;
    if len == 0 {
        return Ok(String::new());
    }
    let ptr = call_wasm_helper_i32(inst, "axiom_str_ptr", &[WasmVal::I64(handle)])?;
    if ptr < 0 {
        return Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Negative guest Str pointer {ptr}"),
        ));
    }
    let mem = inst.memory().ok_or_else(|| {
        GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            "Wasm module does not export linear memory for Str decoding",
        )
    })?;
    let bytes = mem
        .read_bytes(&inst.store, ptr as u32, len)
        .map_err(|e| GateError::sandbox(ERR_GATE_EXECUTION_ERROR, format!("Wasm Str read failed: {e}")))?;
    String::from_utf8(bytes)
        .map_err(|e| GateError::sandbox(ERR_GATE_EXECUTION_ERROR, format!("Invalid UTF-8 in Wasm Str: {e}")))
}

fn encode_wasm_value_word(
    inst: &mut SandboxedInstance,
    val: &serde_json::Value,
    fty: &str,
    ctx: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
    depth: usize,
) -> Result<u64, GateError> {
    if depth > MAX_WASM_COMPOSITE_DEPTH {
        return Err(GateError::SchemaInvalid(format!(
            "Composite argument nesting depth exceeded limit ({MAX_WASM_COMPOSITE_DEPTH}) in {ctx}"
        )));
    }
    if parse_cap_type(fty).is_some() {
        return Ok(val.as_u64().unwrap_or(0));
    }
    if is_str_type(fty) {
        let s = match val {
            serde_json::Value::String(st) => st.clone(),
            other => other.to_string(),
        };
        return Ok(alloc_wasm_str_arg(inst, &s)? as u64);
    }
    if let Some((_, elem_ty)) = parse_vec_type(fty) {
        return Ok(alloc_wasm_vec_arg(
            inst,
            val,
            ctx,
            &elem_ty,
            wire_typedefs,
            enums,
            depth + 1,
        )? as u64);
    }
    let clean = fty
        .trim()
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim();
    if wire_typedefs.contains_key(clean) {
        let sub_ptr = alloc_wasm_composite_arg(inst, val, clean, wire_typedefs, enums, depth + 1)?;
        return Ok((sub_ptr as u32) as u64);
    }
    scalar_field_word_from_json(val, clean, ctx)
}

fn alloc_wasm_vec_arg(
    inst: &mut SandboxedInstance,
    val: &serde_json::Value,
    param_name: &str,
    elem_ty: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
    depth: usize,
) -> Result<i64, GateError> {
    if depth > MAX_WASM_COMPOSITE_DEPTH {
        return Err(GateError::SchemaInvalid(format!(
            "Vec argument nesting depth exceeded limit ({MAX_WASM_COMPOSITE_DEPTH}) in {param_name}"
        )));
    }
    let arr_vals: Vec<serde_json::Value> = match val {
        serde_json::Value::Array(a) => a.clone(),
        serde_json::Value::String(s) if elem_ty.trim() == "u8" => {
            if let Ok(parsed_arr) = serde_json::from_str::<Vec<serde_json::Value>>(s) {
                parsed_arr
            } else {
                s.as_bytes().iter().map(|&b| serde_json::json!(b)).collect()
            }
        }
        _ => {
            return Err(GateError::SchemaInvalid(format!(
                "Vec<{elem_ty}> parameter '{param_name}' requires a JSON array, got {val}"
            )));
        }
    };

    let handle = call_wasm_helper_i64(
        inst,
        "axiom_vec_alloc",
        &[WasmVal::I64(arr_vals.len() as i64)],
    )?;
    for (idx, item) in arr_vals.iter().enumerate() {
        let word = encode_wasm_value_word(
            inst,
            item,
            elem_ty,
            &format!("{param_name}[{idx}]"),
            wire_typedefs,
            enums,
            depth + 1,
        )?;
        let _ = call_wasm_helper_i64(
            inst,
            "axiom_vec_push_u64",
            &[WasmVal::I64(handle), WasmVal::I64(word as i64)],
        )?;
    }
    Ok(handle)
}

fn extract_enum_short_field_name(cls_name: &str, fname: &str, v_idx: usize) -> Option<String> {
    if !fname.starts_with("__variant__") {
        return None;
    }
    let parts: Vec<&str> = fname.split("__").collect();
    if parts.len() < 5 {
        return None;
    }
    let parsed_idx = parts[2].parse::<usize>().ok()?;
    if parsed_idx != v_idx {
        return None;
    }
    let v_name = parts[3];
    let inst_suffix = cls_name
        .split_once("__inst__")
        .map(|(_, s)| format!("__inst__{s}"));
    let short_f = if let Some(ref suf) = inst_suffix {
        let inst_prefix = format!("__variant__{v_idx}__{v_name}{suf}__");
        let plain_prefix = format!("__variant__{v_idx}__{v_name}__");
        if let Some(rest) = fname.strip_prefix(&inst_prefix) {
            rest.to_string()
        } else if let Some(rest) = fname.strip_prefix(&plain_prefix) {
            rest.to_string()
        } else {
            parts[4..].join("__")
        }
    } else {
        parts[4..].join("__")
    };
    if short_f.is_empty()
        || short_f == "_unit"
        || short_f == "__unit"
        || short_f.ends_with("__unit")
    {
        return None;
    }
    Some(short_f)
}

fn alloc_wasm_composite_arg(
    inst: &mut SandboxedInstance,
    val: &serde_json::Value,
    ty_name: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
    depth: usize,
) -> Result<i32, GateError> {
    if depth > MAX_WASM_COMPOSITE_DEPTH {
        return Err(GateError::SchemaInvalid(format!(
            "Composite struct nesting depth exceeded limit ({MAX_WASM_COMPOSITE_DEPTH}) for '{ty_name}'"
        )));
    }
    let clean_ty = ty_name
        .trim()
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim();
    let fields = wire_typedefs.get(clean_ty).ok_or_else(|| {
        GateError::SchemaInvalid(format!("Unknown composite parameter type '{clean_ty}'"))
    })?;
    let norm = normalize_composite_arg_json(val, clean_ty, enums)?;
    let obj = norm.as_object().ok_or_else(|| {
        GateError::SchemaInvalid(format!("Normalized value for '{clean_ty}' is not an object"))
    })?;

    let is_enum = fields
        .first()
        .is_some_and(|(fnm, _)| fnm == "__axiom_enum_tag");
    let active_tag = if is_enum {
        obj.get("tag").and_then(|x| x.as_u64()).unwrap_or(0)
    } else {
        0
    };

    let mut slot_words: Vec<u64> = Vec::with_capacity(fields.len());
    for (fname, fty) in fields {
        if fname == "__axiom_enum_tag" {
            slot_words.push(active_tag);
            continue;
        }
        if is_enum && fname.starts_with("__variant__") {
            let Some(short_field) =
                extract_enum_short_field_name(clean_ty, fname, active_tag as usize)
            else {
                slot_words.push(default_zero_word_for_type(fty));
                continue;
            };
            let fval = obj.get(&short_field).ok_or_else(|| {
                GateError::SchemaInvalid(format!(
                    "Missing payload field '{short_field}' on '{clean_ty}'"
                ))
            })?;
            slot_words.push(encode_wasm_value_word(
                inst,
                fval,
                fty,
                &format!("{clean_ty}.{short_field}"),
                wire_typedefs,
                enums,
                depth + 1,
            )?);
            continue;
        }
        let fval = obj.get(fname).ok_or_else(|| {
            GateError::SchemaInvalid(format!("Missing field '{fname}' on struct '{clean_ty}'"))
        })?;
        slot_words.push(encode_wasm_value_word(
            inst,
            fval,
            fty,
            &format!("{clean_ty}.{fname}"),
            wire_typedefs,
            enums,
            depth + 1,
        )?);
    }

    let total_bytes = 8usize + slot_words.len() * 8;
    let ptr = inst.guest_alloc(total_bytes, 8).map_err(|e| {
        GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Failed allocating Wasm guest struct '{clean_ty}': {e}"),
        )
    })?;
    let mem = inst.memory().ok_or_else(|| {
        GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            "Wasm module does not export linear memory for struct marshaling",
        )
    })?;

    let mut raw_buf = Vec::with_capacity(total_bytes);
    raw_buf.extend_from_slice(&1u64.to_le_bytes());
    for w in slot_words {
        raw_buf.extend_from_slice(&w.to_le_bytes());
    }
    mem.write_bytes(&mut inst.store, ptr, &raw_buf)
        .map_err(|e| GateError::sandbox(ERR_GATE_EXECUTION_ERROR, format!("Wasm struct write failed: {e}")))?;

    Ok(ptr as i32)
}

fn decode_scalar_word_to_json(word: u64, fty: &str) -> serde_json::Value {
    match fty.trim() {
        "u8" => serde_json::json!(word & 0xFF),
        "u16" => serde_json::json!(word & 0xFFFF),
        "u32" => serde_json::json!(word & 0xFFFF_FFFF),
        "u64" => serde_json::json!(word),
        "i8" => serde_json::json!((word as i8) as i64),
        "i16" => serde_json::json!((word as i16) as i64),
        "i32" => serde_json::json!((word as i32) as i64),
        "i64" => serde_json::json!(word as i64),
        "f64" => serde_json::json!(f64::from_bits(word)),
        "f32" => serde_json::json!(f32::from_bits(word as u32) as f64),
        "bool" => serde_json::json!((word & 1) != 0),
        _ => serde_json::json!(word),
    }
}

fn decode_wasm_word_for_type(
    inst: &mut SandboxedInstance,
    word: u64,
    fty: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
    depth: usize,
) -> Result<serde_json::Value, GateError> {
    if depth > MAX_WASM_COMPOSITE_DEPTH {
        return Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Wasm return decode recursion limit ({MAX_WASM_COMPOSITE_DEPTH}) exceeded"),
        ));
    }
    if parse_cap_type(fty).is_some() {
        return Ok(serde_json::json!(word));
    }
    if is_str_type(fty) {
        return Ok(serde_json::json!(decode_wasm_str_handle(inst, word as i64)?));
    }
    if let Some((_, elem_ty)) = parse_vec_type(fty) {
        return decode_wasm_vec_handle(inst, word as i64, &elem_ty, wire_typedefs, enums, depth + 1);
    }
    let clean = fty
        .trim()
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim();
    if wire_typedefs.contains_key(clean) {
        return decode_wasm_composite_return(
            inst,
            word as i32,
            clean,
            wire_typedefs,
            enums,
            depth + 1,
        );
    }
    Ok(decode_scalar_word_to_json(word, clean))
}

fn decode_wasm_vec_handle(
    inst: &mut SandboxedInstance,
    handle: i64,
    elem_ty: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
    depth: usize,
) -> Result<serde_json::Value, GateError> {
    if depth > MAX_WASM_COMPOSITE_DEPTH {
        return Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Wasm Vec decode recursion limit ({MAX_WASM_COMPOSITE_DEPTH}) exceeded"),
        ));
    }
    let len_i64 = call_wasm_helper_i64(inst, "axiom_vec_len", &[WasmVal::I64(handle)])?;
    if len_i64 < 0 {
        return Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Negative guest Vec length {len_i64}"),
        ));
    }
    let len = usize::try_from(len_i64).map_err(|_| {
        GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Guest Vec length {len_i64} overflows host usize"),
        )
    })?;
    let mem_bytes = inst
        .memory()
        .map(|m| m.byte_size(&inst.store))
        .unwrap_or(0);
    let max_possible_elems = (mem_bytes / 8).min(MAX_DECODE_VEC_LEN);
    if len > max_possible_elems {
        return Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!(
                "Guest Vec length {len} exceeds linear memory capacity ({max_possible_elems} elements for {mem_bytes} bytes)"
            ),
        ));
    }
    let mut items = Vec::with_capacity(len);
    for idx in 0..len {
        let w = call_wasm_helper_i64(
            inst,
            "axiom_vec_get_u64",
            &[WasmVal::I64(handle), WasmVal::I64(idx as i64)],
        )? as u64;
        items.push(decode_wasm_word_for_type(
            inst,
            w,
            elem_ty,
            wire_typedefs,
            enums,
            depth + 1,
        )?);
    }
    Ok(serde_json::Value::Array(items))
}

fn decode_wasm_composite_return(
    inst: &mut SandboxedInstance,
    ptr: i32,
    ty_name: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
    depth: usize,
) -> Result<serde_json::Value, GateError> {
    if depth > MAX_WASM_COMPOSITE_DEPTH {
        return Err(GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!(
                "Wasm composite return recursion limit ({MAX_WASM_COMPOSITE_DEPTH}) exceeded on '{ty_name}'"
            ),
        ));
    }
    let clean_ty = ty_name
        .trim()
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim();
    let fields = wire_typedefs.get(clean_ty).ok_or_else(|| {
        GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Unknown composite return type '{clean_ty}'"),
        )
    })?;
    let words = inst
        .read_guest_struct_u64_fields(ptr, fields.len())
        .map_err(|e| {
            GateError::sandbox(
                ERR_GATE_EXECUTION_ERROR,
                format!("Failed reading Wasm composite return '{clean_ty}': {e}"),
            )
        })?;

    let is_enum = fields
        .first()
        .is_some_and(|(fnm, _)| fnm == "__axiom_enum_tag");
    if is_enum {
        let tag = words.first().copied().unwrap_or(0) as usize;
        let variant_name = enums
            .get(clean_ty)
            .and_then(|vs| vs.get(tag))
            .map(|v| {
                v.name
                    .split("__inst__")
                    .next()
                    .unwrap_or(&v.name)
                    .to_string()
            })
            .unwrap_or_else(|| tag.to_string());
        let mut out = serde_json::Map::new();
        out.insert("tag".into(), serde_json::json!(tag));
        out.insert("variant".into(), serde_json::json!(variant_name));

        for ((fname, fty), &w) in fields.iter().zip(words.iter()).skip(1) {
            if let Some(short_f) = extract_enum_short_field_name(clean_ty, fname, tag) {
                let decoded =
                    decode_wasm_word_for_type(inst, w, fty, wire_typedefs, enums, depth + 1)?;
                out.insert(short_f, decoded);
            }
        }
        return Ok(serde_json::Value::Object(out));
    }

    let mut out = serde_json::Map::new();
    for ((fname, fty), &w) in fields.iter().zip(words.iter()) {
        let decoded = decode_wasm_word_for_type(inst, w, fty, wire_typedefs, enums, depth + 1)?;
        out.insert(fname.clone(), decoded);
    }
    Ok(serde_json::Value::Object(out))
}

#[allow(clippy::type_complexity)]
fn build_wasm_ffi_arg(
    inst: &mut SandboxedInstance,
    val: &serde_json::Value,
    param_name: &str,
    param_ty: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
    stage_slices_directly: bool,
) -> Result<(FfiValue, Option<(String, u64, usize, String)>), GateError> {
    if parse_cap_type(param_ty).is_some() {
        return Ok((FfiValue::I64(val.as_u64().unwrap_or(0) as i64), None));
    }

    if is_str_type(param_ty) {
        let s = match val {
            serde_json::Value::String(st) => st.clone(),
            other => other.to_string(),
        };
        let handle = alloc_wasm_str_arg(inst, &s)?;
        return Ok((FfiValue::I64(handle), None));
    }

    if let Some((is_mut, elem_ty)) = parse_vec_type(param_ty) {
        let handle = alloc_wasm_vec_arg(inst, val, param_name, &elem_ty, wire_typedefs, enums, 0)?;
        let mut_rec = is_mut.then(|| {
            (
                param_name.to_string(),
                handle as u64,
                0usize,
                format!("__v70_vec__:{elem_ty}"),
            )
        });
        return Ok((FfiValue::I64(handle), mut_rec));
    }

    if let Some((is_mut, elem_ty)) = parse_slice_type(param_ty) {
        let arr_vals: Vec<serde_json::Value> = match val {
            serde_json::Value::Array(a) => a.clone(),
            serde_json::Value::String(s) if elem_ty == "u8" => {
                if let Ok(parsed_arr) = serde_json::from_str::<Vec<serde_json::Value>>(s) {
                    parsed_arr
                } else {
                    s.as_bytes().iter().map(|&b| serde_json::json!(b)).collect()
                }
            }
            _ => {
                return Err(GateError::SchemaInvalid(format!(
                    "Slice parameter '{param_name}: {param_ty}' requires a JSON array, got {val}"
                )));
            }
        };

        if stage_slices_directly {
            let mut words = Vec::with_capacity(arr_vals.len());
            for (idx, x) in arr_vals.iter().enumerate() {
                words.push(scalar_field_word_from_json(
                    x,
                    elem_ty,
                    &format!("{param_name}[{idx}]"),
                )?);
            }
            let handle = call_wasm_helper_i64(
                inst,
                "axiom_slice_alloc",
                &[WasmVal::I64(words.len() as i64)],
            )? as u64;
            if !words.is_empty() {
                let word_off = (handle >> 32) as usize;
                let byte_off = u32::try_from(word_off.saturating_mul(8)).map_err(|_| {
                    GateError::sandbox(ERR_GATE_EXECUTION_ERROR, "Direct slice byte offset overflow")
                })?;
                let mem = inst.memory().ok_or_else(|| {
                    GateError::sandbox(
                        ERR_GATE_EXECUTION_ERROR,
                        "Wasm module does not export linear memory for slice staging",
                    )
                })?;
                let mut raw = Vec::with_capacity(words.len() * 8);
                for &w in &words {
                    raw.extend_from_slice(&w.to_le_bytes());
                }
                mem.write_bytes(&mut inst.store, byte_off, &raw).map_err(|e| {
                    GateError::sandbox(
                        ERR_GATE_EXECUTION_ERROR,
                        format!("Direct slice write failed: {e}"),
                    )
                })?;
            }
            let mut_rec = is_mut.then(|| {
                (
                    param_name.to_string(),
                    handle,
                    words.len(),
                    elem_ty.to_string(),
                )
            });
            return Ok((FfiValue::I64(handle as i64), mut_rec));
        }

        let fv = match elem_ty {
            "u8" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(checked_narrow_u64::<u8>(
                        parse_u64_json_arg(x, param_name)?,
                        "u8",
                        param_name,
                    )?);
                }
                FfiValue::SliceU8(v)
            }
            "u16" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(u64::from(checked_narrow_u64::<u16>(
                        parse_u64_json_arg(x, param_name)?,
                        "u16",
                        param_name,
                    )?));
                }
                FfiValue::SliceU64(v)
            }
            "u32" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(u64::from(checked_narrow_u64::<u32>(
                        parse_u64_json_arg(x, param_name)?,
                        "u32",
                        param_name,
                    )?));
                }
                FfiValue::SliceU64(v)
            }
            "u64" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(parse_u64_json_arg(x, param_name)?);
                }
                FfiValue::SliceU64(v)
            }
            "i8" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(i64::from(checked_narrow_i64::<i8>(
                        parse_i64_json_arg(x, param_name)?,
                        "i8",
                        param_name,
                    )?));
                }
                FfiValue::SliceI64(v)
            }
            "i16" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(i64::from(checked_narrow_i64::<i16>(
                        parse_i64_json_arg(x, param_name)?,
                        "i16",
                        param_name,
                    )?));
                }
                FfiValue::SliceI64(v)
            }
            "i32" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(i64::from(checked_narrow_i64::<i32>(
                        parse_i64_json_arg(x, param_name)?,
                        "i32",
                        param_name,
                    )?));
                }
                FfiValue::SliceI64(v)
            }
            "i64" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(parse_i64_json_arg(x, param_name)?);
                }
                FfiValue::SliceI64(v)
            }
            "f64" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(parse_f64_json_arg(x, param_name)?);
                }
                FfiValue::SliceF64(v)
            }
            "f32" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    let f = parse_f64_json_arg(x, param_name)? as f32;
                    if !f.is_finite() {
                        return Err(GateError::SchemaInvalid(format!(
                            "Float value overflows finite f32 range in {param_name}"
                        )));
                    }
                    v.push(f);
                }
                FfiValue::SliceF32(v)
            }
            "bool" => {
                let mut v = Vec::with_capacity(arr_vals.len());
                for x in &arr_vals {
                    v.push(u64::from(parse_bool_json_arg(x, param_name)?));
                }
                FfiValue::SliceU64(v)
            }
            other => {
                return Err(GateError::SchemaInvalid(format!(
                    "Unsupported slice element type '{other}'"
                )));
            }
        };
        return Ok((fv, None));
    }

    let clean = param_ty
        .trim()
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim();
    let fv = match clean {
        "u8" => FfiValue::U8(checked_narrow_u64::<u8>(
            parse_u64_json_arg(val, param_name)?,
            "u8",
            param_name,
        )?),
        "u16" => FfiValue::U16(checked_narrow_u64::<u16>(
            parse_u64_json_arg(val, param_name)?,
            "u16",
            param_name,
        )?),
        "u32" => FfiValue::U32(checked_narrow_u64::<u32>(
            parse_u64_json_arg(val, param_name)?,
            "u32",
            param_name,
        )?),
        "u64" => FfiValue::U64(parse_u64_json_arg(val, param_name)?),
        "i8" => FfiValue::I8(checked_narrow_i64::<i8>(
            parse_i64_json_arg(val, param_name)?,
            "i8",
            param_name,
        )?),
        "i16" => FfiValue::I16(checked_narrow_i64::<i16>(
            parse_i64_json_arg(val, param_name)?,
            "i16",
            param_name,
        )?),
        "i32" => FfiValue::I32(checked_narrow_i64::<i32>(
            parse_i64_json_arg(val, param_name)?,
            "i32",
            param_name,
        )?),
        "i64" => FfiValue::I64(parse_i64_json_arg(val, param_name)?),
        "f64" => FfiValue::F64(parse_f64_json_arg(val, param_name)?),
        "f32" => {
            let f = parse_f64_json_arg(val, param_name)? as f32;
            if !f.is_finite() {
                return Err(GateError::SchemaInvalid(format!(
                    "Float value overflows finite f32 range in {param_name}"
                )));
            }
            FfiValue::F32(f)
        }
        "bool" => FfiValue::Bool(parse_bool_json_arg(val, param_name)?),
        other if wire_typedefs.contains_key(other) => {
            let ptr = alloc_wasm_composite_arg(inst, val, other, wire_typedefs, enums, 0)?;
            FfiValue::I32(ptr)
        }
        other => {
            return Err(GateError::SchemaInvalid(format!(
                "Unsupported parameter type '{other}' for '{param_name}'"
            )));
        }
    };
    Ok((fv, None))
}

fn ffi_slice_to_json(val: &FfiValue, elem_ty: &str) -> serde_json::Value {
    match val {
        FfiValue::SliceU8(v) => serde_json::json!(v),
        FfiValue::SliceU64(v) => {
            if elem_ty == "bool" {
                serde_json::json!(v.iter().map(|&w| (w & 1) != 0).collect::<Vec<_>>())
            } else if elem_ty == "u32" {
                serde_json::json!(v.iter().map(|&w| w & 0xFFFF_FFFF).collect::<Vec<_>>())
            } else if elem_ty == "u16" {
                serde_json::json!(v.iter().map(|&w| w & 0xFFFF).collect::<Vec<_>>())
            } else {
                serde_json::json!(v)
            }
        }
        FfiValue::SliceI64(v) => serde_json::json!(v),
        FfiValue::SliceF64(v) => serde_json::json!(v),
        FfiValue::SliceF32(v) => serde_json::json!(v.iter().map(|&x| x as f64).collect::<Vec<_>>()),
        other => other.to_json(),
    }
}

fn decode_wasm_return_value(
    inst: &mut SandboxedInstance,
    outs: &[FfiValue],
    ret_type: &str,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
) -> Result<serde_json::Value, GateError> {
    let clean = ret_type
        .trim()
        .trim_start_matches("mut ")
        .trim_start_matches('&')
        .trim();
    if clean == "unit" || clean == "()" {
        return Ok(serde_json::Value::Null);
    }
    let first = outs.first().ok_or_else(|| {
        GateError::sandbox(
            ERR_GATE_EXECUTION_ERROR,
            format!("Wasm function with return type '{ret_type}' returned 0 values"),
        )
    })?;

    if parse_cap_type(ret_type).is_some() {
        let v = match first {
            FfiValue::I64(x) => *x as u64,
            FfiValue::U64(x) => *x,
            FfiValue::I32(x) => (*x as u32) as u64,
            _ => 0,
        };
        return Ok(serde_json::json!(v));
    }

    if is_str_type(ret_type) {
        let handle = match first {
            FfiValue::I64(h) => *h,
            FfiValue::U64(h) => *h as i64,
            FfiValue::I32(h) => *h as i64,
            other => {
                return Err(GateError::sandbox(
                    ERR_GATE_EXECUTION_ERROR,
                    format!("Expected Str i64 handle, got {other:?}"),
                ));
            }
        };
        return Ok(serde_json::json!(decode_wasm_str_handle(inst, handle)?));
    }

    if let Some((_, elem_ty)) = parse_vec_type(ret_type) {
        let handle = match first {
            FfiValue::I64(h) => *h,
            FfiValue::U64(h) => *h as i64,
            FfiValue::I32(h) => *h as i64,
            other => {
                return Err(GateError::sandbox(
                    ERR_GATE_EXECUTION_ERROR,
                    format!("Expected Vec<{elem_ty}> i64 handle, got {other:?}"),
                ));
            }
        };
        return decode_wasm_vec_handle(inst, handle, &elem_ty, wire_typedefs, enums, 0);
    }

    if wire_typedefs.contains_key(clean) {
        let ptr = match first {
            FfiValue::I32(p) => *p,
            FfiValue::I64(p) => *p as i32,
            other => {
                return Err(GateError::sandbox(
                    ERR_GATE_EXECUTION_ERROR,
                    format!("Expected guest struct pointer for '{clean}', got {other:?}"),
                ));
            }
        };
        return decode_wasm_composite_return(inst, ptr, clean, wire_typedefs, enums, 0);
    }

    let json_val = match clean {
        "u8" => match first {
            FfiValue::I32(v) => serde_json::json!((*v as u8) as u64),
            FfiValue::I64(v) => serde_json::json!((*v as u8) as u64),
            other => other.to_json(),
        },
        "u16" => match first {
            FfiValue::I32(v) => serde_json::json!((*v as u16) as u64),
            FfiValue::I64(v) => serde_json::json!((*v as u16) as u64),
            other => other.to_json(),
        },
        "u32" => match first {
            FfiValue::I32(v) => serde_json::json!((*v as u32) as u64),
            FfiValue::I64(v) => serde_json::json!((*v as u32) as u64),
            other => other.to_json(),
        },
        "u64" => match first {
            FfiValue::I64(v) => serde_json::json!(*v as u64),
            FfiValue::U64(u) => serde_json::json!(*u),
            FfiValue::I32(v) => serde_json::json!((*v as u32) as u64),
            other => other.to_json(),
        },
        "i8" => match first {
            FfiValue::I32(v) => serde_json::json!((*v as i8) as i64),
            FfiValue::I64(v) => serde_json::json!((*v as i8) as i64),
            other => other.to_json(),
        },
        "i16" => match first {
            FfiValue::I32(v) => serde_json::json!((*v as i16) as i64),
            FfiValue::I64(v) => serde_json::json!((*v as i16) as i64),
            other => other.to_json(),
        },
        "i32" => match first {
            FfiValue::I32(v) => serde_json::json!(*v as i64),
            FfiValue::I64(v) => serde_json::json!((*v as i32) as i64),
            other => other.to_json(),
        },
        "i64" => match first {
            FfiValue::I64(v) => serde_json::json!(*v),
            FfiValue::U64(u) => serde_json::json!(*u as i64),
            other => other.to_json(),
        },
        "bool" => match first {
            FfiValue::Bool(b) => serde_json::json!(*b),
            FfiValue::I32(v) => serde_json::json!(*v != 0),
            FfiValue::I64(v) => serde_json::json!(*v != 0),
            other => other.to_json(),
        },
        "f32" => match first {
            FfiValue::F32(f) => serde_json::json!(*f as f64),
            other => other.to_json(),
        },
        "f64" => match first {
            FfiValue::F64(f) => serde_json::json!(*f),
            other => other.to_json(),
        },
        _ => first.to_json(),
    };
    Ok(json_val)
}

/// Invokes a typed Wasm32-WASI AXIOM function inside `SandboxedInstance` with full `v7.0`
/// `Str`, `Vec<T>`, `Cap<...>`, `Result<T, E>`, slice, struct, and enum marshaling.
#[allow(clippy::too_many_arguments)]
pub fn invoke_wasm_typed(
    inst: &mut SandboxedInstance,
    func_name: &str,
    param_specs: &[(String, String)],
    ret_type: &str,
    args_json: &[serde_json::Value],
    fuel_budget: Option<u64>,
    wire_typedefs: &HashMap<String, Vec<(String, String)>>,
    enums: &HashMap<String, Vec<SurfaceVariant>>,
) -> Result<(serde_json::Value, BTreeMap<String, serde_json::Value>, u64), GateError> {
    call_wasm_v70_reset_if_present(inst)?;
    inst.store.data_mut().bump_alloc_base = WASM_HOST_STRUCT_ARG_BASE;
    inst.store.data_mut().bump_alloc_offset = WASM_HOST_STRUCT_ARG_BASE;

    let has_v70_runtime = inst
        .instance
        .get_func(&inst.store, "axiom_v70_reset")
        .is_some();
    let stage_slices_directly = has_v70_runtime
        && (type_uses_v70_features(ret_type)
            || param_specs.iter().any(|(_, pty)| type_uses_v70_features(pty))
            || wire_typedefs
                .values()
                .any(|fields| fields.iter().any(|(_, fty)| type_uses_v70_features(fty))));

    let mut ffi_args = Vec::with_capacity(param_specs.len());
    let mut direct_mut_records: Vec<(String, u64, usize, String)> = Vec::new();
    for ((p_name, p_ty), p_val) in param_specs.iter().zip(args_json.iter()) {
        let (fv, mut_rec) = build_wasm_ffi_arg(
            inst,
            p_val,
            p_name,
            p_ty,
            wire_typedefs,
            enums,
            stage_slices_directly,
        )?;
        ffi_args.push(fv);
        if let Some(rec) = mut_rec {
            direct_mut_records.push(rec);
        }
    }

    let (outs, stats) = inst
        .invoke_with_slices(func_name, &mut ffi_args, fuel_budget)
        .map_err(|e| GateError::sandbox(e.diagnostic_code(), e.to_string()))?;

    let mut mut_map = BTreeMap::new();
    if !stage_slices_directly {
        for ((p_name, p_ty), after_arg) in param_specs.iter().zip(ffi_args.iter()) {
            if let Some((true, elem_ty)) = parse_slice_type(p_ty) {
                mut_map.insert(p_name.clone(), ffi_slice_to_json(after_arg, elem_ty));
            }
        }
    }
    for (p_name, handle, len, elem_tag) in direct_mut_records {
        if let Some(vec_elem_ty) = elem_tag.strip_prefix("__v70_vec__:") {
            let decoded =
                decode_wasm_vec_handle(inst, handle as i64, vec_elem_ty, wire_typedefs, enums, 0)?;
            mut_map.insert(p_name, decoded);
        } else if len == 0 {
            mut_map.insert(p_name, serde_json::json!([]));
        } else {
            let word_off = (handle >> 32) as usize;
            let byte_off = u32::try_from(word_off.saturating_mul(8)).map_err(|_| {
                GateError::sandbox(ERR_GATE_EXECUTION_ERROR, "Direct slice readback offset overflow")
            })?;
            let mem = inst.memory().ok_or_else(|| {
                GateError::sandbox(
                    ERR_GATE_EXECUTION_ERROR,
                    "Wasm module does not export linear memory for slice readback",
                )
            })?;
            let raw = mem
                .read_bytes(&inst.store, byte_off, len * 8)
                .map_err(|e| {
                    GateError::sandbox(
                        ERR_GATE_EXECUTION_ERROR,
                        format!("Direct slice readback failed: {e}"),
                    )
                })?;
            let mut vals = Vec::with_capacity(len);
            for &chunk in raw.as_chunks::<8>().0 {
                let w = u64::from_le_bytes(chunk);
                vals.push(decode_scalar_word_to_json(w, &elem_tag));
            }
            mut_map.insert(p_name, serde_json::Value::Array(vals));
        }
    }

    let ret_val = decode_wasm_return_value(inst, &outs, ret_type, wire_typedefs, enums)?;
    Ok((ret_val, mut_map, stats.fuel_consumed))
}
