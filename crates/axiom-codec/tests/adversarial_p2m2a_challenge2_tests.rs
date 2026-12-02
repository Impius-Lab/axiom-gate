#![forbid(unsafe_code)]

use axiom_codec::binwire::{decode_binwire, encode_binwire, BINWIRE_MAGIC};
use axiom_codec::cnf_format::{format_cnf, sort_declarations_cnf};
use axiom_codec::isomorphism::{lower_expr, surface_to_wire, wire_to_surface, LexicalEnv};
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::{
    format_wire_sexpr, parse_wire_sexpr, WireDecl, WireExpr, WireFunc, WireModule,
};

// =========================================================================
// 1. CNF RadixAttention KV-Cache Prefix Stability & BLAKE3 Determinism
// =========================================================================

#[test]
fn test_cnf_sorting_contracts_borrows_mut_blake3_determinism_50_permutations() {
    let source = r#"mod test_stability

type Point = {
  x: u64,
  y: u64,
}

fn helper_calc(&p: Point, scale: u64) -> u64
  req scale > 0
  ens scale > 0 {
  let mut acc = p.x;
  acc = acc * scale;
  acc + p.y
}

fn compute_metric(x: u64, y: u64) -> u64
  req x > 0
  req y > 0
  ens x > 0 {
  let mut sum = x + y;
  reg arena1 {
    let mut intermediate = sum * 2;
    intermediate = intermediate + 1;
    alloc_reg(arena1, Point { x: intermediate, y: sum })
  };
  sum
}

fn independent_a() -> u64 {
  let mut a = 10;
  a = a + 5;
  a
}

fn independent_b(&val: u64) -> u64
  req val < 1000 {
  val + 1
}

fn independent_c() -> u64 {
  reg scratch {
    let mut temp = 42;
    temp = temp + 8;
    temp
  }
}
"#;

    let parsed = parse_surface(source).expect("Surface parsing must succeed");
    let base_sorted = sort_declarations_cnf(&parsed.decls);
    let base_formatted = format_cnf(&parsed);
    let base_hash = *blake3::hash(base_formatted.as_bytes()).as_bytes();

    // Generate 50 pseudo-random permutations of declaration order
    let decl_count = parsed.decls.len();
    assert_eq!(decl_count, 6, "Expected 6 declarations in source module");

    for seed in 1..=50 {
        let mut permuted = parsed.decls.clone();
        // Deterministic Fisher-Yates shuffle with LCG
        let mut state = (seed as u64)
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        for i in (1..decl_count).rev() {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let j = (state % ((i + 1) as u64)) as usize;
            permuted.swap(i, j);
        }

        let sorted = sort_declarations_cnf(&permuted);
        let perm_module = axiom_codec::parser::SurfaceModule {
            name: parsed.name.clone(),
            decls: permuted,
        };
        let formatted = format_cnf(&perm_module);
        let hash = *blake3::hash(formatted.as_bytes()).as_bytes();

        // 1. Assert exact declaration sequence equality
        for (idx, (d1, d2)) in base_sorted.iter().zip(sorted.iter()).enumerate() {
            assert_eq!(
                d1.name(),
                d2.name(),
                "Permutation {seed} diverged at declaration {idx}: {:?} vs {:?}",
                d1.name(),
                d2.name()
            );
        }

        // 2. Assert 100% deterministic BLAKE3 digest across repeated iterations
        assert_eq!(
            base_hash, hash,
            "Permutation {seed} produced mismatched BLAKE3 hash: {} vs {}",
            hex::encode(base_hash),
            hex::encode(hash)
        );

        // 3. Assert formatted text exact byte equality
        assert_eq!(
            base_formatted, formatted,
            "Permutation {seed} produced mismatched CNF text"
        );
    }
}

#[test]
fn test_cnf_formatting_idempotence() {
    let source = r#"mod test_idempotence

fn process(&input: u64, factor: u64) -> u64
  req factor > 0
  ens factor > 0 {
  let mut current = input;
  current = current + factor;
  reg scratchpad {
    let mut inner = current * 2;
    inner = inner + 1;
    inner
  }
}
"#;

    let parsed1 = parse_surface(source).expect("Parse 1");
    let cnf1 = format_cnf(&parsed1);
    let parsed2 = parse_surface(&cnf1).expect("Parse 2");
    let cnf2 = format_cnf(&parsed2);
    let parsed3 = parse_surface(&cnf2).expect("Parse 3");
    let cnf3 = format_cnf(&parsed3);

    assert_eq!(cnf1, cnf2, "CNF format must be idempotent on pass 2");
    assert_eq!(cnf2, cnf3, "CNF format must be idempotent on pass 3");

    let hash1 = *blake3::hash(cnf1.as_bytes()).as_bytes();
    let hash2 = *blake3::hash(cnf2.as_bytes()).as_bytes();
    let hash3 = *blake3::hash(cnf3.as_bytes()).as_bytes();
    assert_eq!(hash1, hash2);
    assert_eq!(hash2, hash3);
}

// =========================================================================
// 2. Alpha-Equivalence Across Roundtrips (T_{A <-> B})
// =========================================================================

#[test]
fn test_alpha_equivalence_bound_variables_let_mut_reg() {
    // Function 1 with original variable names
    let src1 = r#"mod alpha_test1

fn compute(x: u64, y: u64) -> u64
  req x > 0
  ens x > 0 {
  let mut acc = x;
  acc = acc + y;
  reg r1 {
    let mut temp = acc * 2;
    temp = temp + 1;
    temp
  }
}
"#;

    // Function 2 with systematically renamed bound variables
    let src2 = r#"mod alpha_test2

fn compute(param_a: u64, param_b: u64) -> u64
  req param_a > 0
  ens param_a > 0 {
  let mut mutated_total = param_a;
  mutated_total = mutated_total + param_b;
  reg r1 {
    let mut inner_val = mutated_total * 2;
    inner_val = inner_val + 1;
    inner_val
  }
}
"#;

    let p1 = parse_surface(src1).expect("Parse 1");
    let p2 = parse_surface(src2).expect("Parse 2");

    let w1 = surface_to_wire(&p1).expect("Lower 1");
    let w2 = surface_to_wire(&p2).expect("Lower 2");

    // 1. Wire function bodies and contracts must be IDENTICAL de Bruijn expressions
    match (&w1.decls[0], &w2.decls[0]) {
        (WireDecl::Func(f1), WireDecl::Func(f2)) => {
            assert_eq!(
                f1.requires, f2.requires,
                "Requires contracts must have identical de Bruijn indices"
            );
            assert_eq!(
                f1.ensures, f2.ensures,
                "Ensures contracts must have identical de Bruijn indices"
            );
            assert_eq!(
                f1.body, f2.body,
                "Function bodies must have identical de Bruijn indices"
            );
            assert_eq!(f1.param_borrows, f2.param_borrows);
        }
        _ => panic!("Expected functions"),
    }

    // 2. WireModule hashes must be identical
    assert_eq!(
        w1.hash, w2.hash,
        "Alpha-equivalent modules must yield identical WireModule BLAKE3 digests"
    );

    // 3. Lifting back to Surface must produce canonical variable names (v_1, v_2, ...)
    let lifted1 = wire_to_surface(&w1).expect("Lift 1");
    let lifted2 = wire_to_surface(&w2).expect("Lift 2");
    assert_eq!(
        lifted1, lifted2,
        "Lifting alpha-equivalent modules must produce structurally identical SurfaceModules"
    );

    // 4. Formatted CNF of both lifted modules must be byte-identical
    let cnf_lifted1 = format_cnf(&lifted1);
    let cnf_lifted2 = format_cnf(&lifted2);
    assert_eq!(cnf_lifted1, cnf_lifted2);
}

#[test]
fn test_alpha_equivalence_shadowed_bindings_nested_let_mut() {
    let src1 = r#"mod shadow1

fn test_shadow(x: u64) -> u64 {
  let mut x = x + 1;
  let mut x = x * 2;
  let mut x = x + 3;
  x
}
"#;

    let src2 = r#"mod shadow2

fn test_shadow(a: u64) -> u64 {
  let mut b = a + 1;
  let mut c = b * 2;
  let mut d = c + 3;
  d
}
"#;

    let p1 = parse_surface(src1).expect("Parse 1");
    let p2 = parse_surface(src2).expect("Parse 2");

    let w1 = surface_to_wire(&p1).expect("Lower 1");
    let w2 = surface_to_wire(&p2).expect("Lower 2");

    // Both should lower to: LetMut(Add(Var(0), 1), LetMut(Mul(Var(0), 2), LetMut(Add(Var(0), 3), Var(0))))
    match (&w1.decls[0], &w2.decls[0]) {
        (WireDecl::Func(f1), WireDecl::Func(f2)) => {
            assert_eq!(f1.body, f2.body);
            assert_eq!(w1.hash, w2.hash);
        }
        _ => panic!("Expected functions"),
    }
}

// =========================================================================
// 3. Boundary Cases: Contracts (Empty, Single, Multiple Clauses)
// =========================================================================

#[test]
fn test_boundary_contracts_empty_single_multiple_clauses() {
    let source = r#"mod contracts_boundary

fn no_contracts(x: u64) -> u64 {
  x + 1
}

fn single_req(x: u64) -> u64
  req x > 10 {
  x - 10
}

fn single_ens(x: u64) -> u64
  ens x > 0 {
  x + 1
}

fn multi_contracts(x: u64, y: u64) -> u64
  req x > 0
  req x <= 100
  req y >= 10
  req y < 50
  req x != y
  ens x > 0
  ens x >= 1
  ens y != 0
  ens x <= 100
  ens x + y == y + x {
  x + y
}
"#;

    let parsed = parse_surface(source).expect("Parse");
    assert_eq!(parsed.decls.len(), 4);

    // Verify clause counts in Surface AST
    match &parsed.decls[0] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(f.requires.len(), 0);
            assert_eq!(f.ensures.len(), 0);
        }
        _ => panic!(),
    }
    match &parsed.decls[1] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(f.requires.len(), 1);
            assert_eq!(f.ensures.len(), 0);
        }
        _ => panic!(),
    }
    match &parsed.decls[2] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(f.requires.len(), 0);
            assert_eq!(f.ensures.len(), 1);
        }
        _ => panic!(),
    }
    match &parsed.decls[3] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(f.requires.len(), 5);
            assert_eq!(f.ensures.len(), 5);
        }
        _ => panic!(),
    }

    // 1. Tri-regime roundtrip: Surface -> Wire
    let wire = surface_to_wire(&parsed).expect("Surface to Wire");

    // 2. Wire -> S-expression -> Wire
    let sexpr = format_wire_sexpr(&wire);
    // Verify no_contracts has no (req ...) or (ens ...)
    assert!(
        !sexpr.contains("(func \"no_contracts\"\n    (params u64)\n    (ret u64)\n    (effects )\n    (req"),
        "Empty contracts must not emit (req )"
    );
    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("Parse Wire SExpr");
    assert_eq!(wire.decls, wire_from_sexpr.decls);

    // 3. Wire -> BinWire v0.2 -> Wire
    let binwire = encode_binwire(&wire).expect("Encode BinWire");
    let wire_from_bin = decode_binwire(&binwire).expect("Decode BinWire");
    assert_eq!(wire.decls, wire_from_bin.decls);

    // 4. Wire -> Surface
    let lifted = wire_to_surface(&wire).expect("Wire to Surface");
    assert_eq!(lifted.decls.len(), 4);

    // Verify multi_contracts has all 5 requires and 5 ensures preserved
    match &lifted.decls[3] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(f.requires.len(), 5);
            assert_eq!(f.ensures.len(), 5);
        }
        _ => panic!(),
    }
}

// =========================================================================
// 4. Boundary Cases: Borrow Parameters (Zero, All, Mixed)
// =========================================================================

#[test]
fn test_boundary_borrow_parameters_zero_all_mixed() {
    let source = r#"mod borrows_boundary

fn zero_params() -> u64 {
  42
}

fn zero_borrows(a: u64, b: u64, c: u64) -> u64 {
  a + b + c
}

fn all_borrows(&a: u64, &b: u64, &c: u64) -> u64 {
  a + b + c
}

fn mixed_borrows(a: u64, &b: u64, c: u64, &d: u64, e: u64) -> u64 {
  a + b + c + d + e
}

fn at_borrow_syntax(@borrow x: u64, y: u64) -> u64 {
  x + y
}
"#;

    let parsed = parse_surface(source).expect("Parse");
    assert_eq!(parsed.decls.len(), 5);

    // Lower to Wire
    let wire = surface_to_wire(&parsed).expect("Lower");

    // Check param_borrows
    match &wire.decls[0] {
        WireDecl::Func(f) => assert_eq!(f.param_borrows, Vec::<bool>::new()),
        _ => panic!(),
    }
    match &wire.decls[1] {
        WireDecl::Func(f) => assert_eq!(f.param_borrows, vec![false, false, false]),
        _ => panic!(),
    }
    match &wire.decls[2] {
        WireDecl::Func(f) => assert_eq!(f.param_borrows, vec![true, true, true]),
        _ => panic!(),
    }
    match &wire.decls[3] {
        WireDecl::Func(f) => assert_eq!(f.param_borrows, vec![false, true, false, true, false]),
        _ => panic!(),
    }
    match &wire.decls[4] {
        WireDecl::Func(f) => assert_eq!(f.param_borrows, vec![true, false]),
        _ => panic!(),
    }

    // Roundtrip Wire -> SExpr -> Wire
    let sexpr = format_wire_sexpr(&wire);
    // SExpr should omit (borrows ...) when all false or empty
    assert!(!sexpr.contains("(func \"zero_borrows\"\n    (params u64 u64 u64)\n    (borrows"));
    // SExpr should include (borrows ...) when any are true
    assert!(sexpr.contains("(borrows true true true)"));
    assert!(sexpr.contains("(borrows false true false true false)"));

    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("Parse SExpr");
    assert_eq!(wire.decls, wire_from_sexpr.decls);

    // Roundtrip Wire -> BinWire -> Wire
    let binwire = encode_binwire(&wire).expect("Encode BinWire");
    let wire_from_bin = decode_binwire(&binwire).expect("Decode BinWire");
    assert_eq!(wire.decls, wire_from_bin.decls);

    // Roundtrip Wire -> Surface
    let lifted = wire_to_surface(&wire).expect("Lift");
    match &lifted.decls[3] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(
                f.params.iter().map(|p| p.is_borrow).collect::<Vec<_>>(),
                vec![false, true, false, true, false]
            );
        }
        _ => panic!(),
    }
}

// =========================================================================
// 5. Shadowed Variable Bindings & de Bruijn Index Arithmetic in Nested let mut & reg
// =========================================================================

#[test]
fn test_nested_shadowed_bindings_debruijn_depth_arithmetic() {
    let source = r#"mod depth_arithmetic

fn test_depth(p1: u64, p2: u64) -> u64 {
  let mut x = p1 + p2;
  reg r1 {
    let mut y = x + p1;
    let mut x = y + 1;
    x = x + 10;
    y = y + 20;
    reg r2 {
      let mut z = x + y;
      z = z + p2;
      z
    }
  }
}
"#;

    let parsed = parse_surface(source).expect("Parse");
    let wire = surface_to_wire(&parsed).expect("Lower");

    let f = match &wire.decls[0] {
        WireDecl::Func(f) => f,
        _ => panic!(),
    };

    // Trace expected de Bruijn indices:
    // Params: p1 (depth - 1 - 0 = index 1), p2 (depth - 1 - 1 = index 0)
    // Initial env: [p1, p2].
    // let mut x = p1 + p2 (x at env index 2, stack=[p1, p2, x], depth=3)
    //   p1 = Var(1), p2 = Var(0)
    // reg r1 {
    //   let mut y = x + p1 (y at stack[3], stack=[p1, p2, x, y], depth=4)
    //     x = Var(0), p1 = Var(2)
    //   let mut x = y + 1 (shadowed x at stack[4], stack=[p1, p2, x_outer, y, x_inner], depth=5)
    //     y = Var(0)
    //   x = x + 10 (target is innermost x -> Var(0), val uses Var(0))
    //     AssignMut(0, Add(Var(0), 10), ...)
    //   y = y + 20 (target is y at stack[3] -> depth 5 - 1 - 3 = index 1 -> Var(1))
    //     AssignMut(1, Add(Var(1), 20), ...)
    //   reg r2 {
    //     let mut z = x + y (z at stack[5], stack=[p1, p2, x_outer, y, x_inner, z], depth=6)
    //       x = Var(0), y = Var(1)
    //     z = z + p2 (target is z -> Var(0), p2 is at stack[1] -> depth 6 - 1 - 1 = 4 -> Var(4))
    //       AssignMut(0, Add(Var(0), ConstU64(4)), Var(0))
    //   }
    // }

    // Verify AssignMut target indices inside the AST structure:
    fn find_assign_mut_indices(expr: &WireExpr, indices: &mut Vec<u32>) {
        match expr {
            WireExpr::AssignMut(idx, val, body) => {
                indices.push(*idx);
                find_assign_mut_indices(val, indices);
                find_assign_mut_indices(body, indices);
            }
            WireExpr::LetMut(val, body) | WireExpr::Let(val, body) => {
                find_assign_mut_indices(val, indices);
                find_assign_mut_indices(body, indices);
            }
            WireExpr::RegionScope(_, body) => {
                find_assign_mut_indices(body, indices);
            }
            WireExpr::Add(l, r) | WireExpr::Sub(l, r) | WireExpr::Mul(l, r) => {
                find_assign_mut_indices(l, indices);
                find_assign_mut_indices(r, indices);
            }
            WireExpr::Block(exprs) => {
                for e in exprs {
                    find_assign_mut_indices(e, indices);
                }
            }
            _ => {}
        }
    }

    let mut assign_indices = Vec::new();
    find_assign_mut_indices(&f.body, &mut assign_indices);

    // Three assignments:
    // 1. x = x + 10 (innermost x) -> idx 0
    // 2. y = y + 20 (outer y) -> idx 1
    // 3. z = z + p2 (innermost z) -> idx 0
    assert_eq!(
        assign_indices,
        vec![0, 1, 0],
        "AssignMut indices must match expected de Bruijn stack positions"
    );

    // Full roundtrip to Surface and back to Wire
    let lifted = wire_to_surface(&wire).expect("Lift");
    let re_lowered = surface_to_wire(&lifted).expect("Re-lower");
    assert_eq!(
        wire.decls, re_lowered.decls,
        "Isomorphism roundtrip must preserve exact de Bruijn representation"
    );
}

// =========================================================================
// 6. Adversarial Edge Cases & Compatibility
// =========================================================================

#[test]
fn test_adversarial_binwire_v01_legacy_compatibility() {
    // Manually construct a valid BinWire payload with minor version 0x01 (legacy, without contracts or borrows)
    let mut payload = Vec::new();
    payload.push(0x01); // OP_MODULE
    payload.extend_from_slice(&1u32.to_le_bytes()); // 1 decl

    payload.push(0x02); // OP_FUNC
    // name = "legacy_fn"
    let name = "legacy_fn";
    payload.extend_from_slice(&(name.len() as u32).to_le_bytes());
    payload.extend_from_slice(name.as_bytes());
    // 1 param: "u64"
    payload.extend_from_slice(&1u32.to_le_bytes());
    let pty = "u64";
    payload.extend_from_slice(&(pty.len() as u32).to_le_bytes());
    payload.extend_from_slice(pty.as_bytes());
    // NOTE: In v0.1, NO borrows byte array is encoded!
    // ret_type = "u64"
    let rty = "u64";
    payload.extend_from_slice(&(rty.len() as u32).to_le_bytes());
    payload.extend_from_slice(rty.as_bytes());
    // effects = 0
    payload.extend_from_slice(&0u32.to_le_bytes());
    // NOTE: In v0.1, NO requires or ensures counts or expressions are encoded!
    // body: ConstU64(123)
    payload.push(0x11); // OP_CONST_U64
    payload.extend_from_slice(&123u64.to_le_bytes());

    // Compute checksum and construct full 40-byte header
    let checksum = *blake3::hash(&payload).as_bytes();
    let mut binwire = Vec::new();
    binwire.extend_from_slice(&BINWIRE_MAGIC); // 0..4: "AXIO"
    binwire.push(0x00); // 4: major 0
    binwire.push(0x01); // 5: minor 1 (LEGACY)
    binwire.extend_from_slice(&0u16.to_le_bytes()); // 6..8: dialect bitfield
    binwire.extend_from_slice(&checksum); // 8..40: checksum
    binwire.extend_from_slice(&payload); // 40..: payload

    // Decode with legacy compatibility mode
    let decoded = decode_binwire(&binwire).expect("Legacy v0.1 BinWire must decode cleanly");
    assert_eq!(decoded.decls.len(), 1);
    match &decoded.decls[0] {
        WireDecl::Func(f) => {
            assert_eq!(f.name, "legacy_fn");
            assert_eq!(f.params, vec!["u64"]);
            assert_eq!(f.param_borrows, vec![false]);
            assert!(f.requires.is_empty());
            assert!(f.ensures.is_empty());
            assert_eq!(f.body, WireExpr::ConstU64(123));
        }
        _ => panic!(),
    }
}

#[test]
fn test_adversarial_deeply_nested_reg_and_mut_depth_40() {
    // Generate 40 levels of nested let mut and reg blocks
    let depth = 40;
    let mut src = String::from("mod deep_nesting\n\nfn deep_calc(init: u64) -> u64 {\n");
    for d in 1..=depth {
        let pad = "  ".repeat(d);
        if d % 2 == 1 {
            src.push_str(&format!("{pad}let mut v{d} = "));
            if d == 1 {
                src.push_str("init;\n");
            } else {
                src.push_str(&format!("v{} + 1;\n", d - 1));
            }
        } else {
            src.push_str(&format!("{pad}reg r{d} {{\n"));
            src.push_str(&format!("{pad}  let mut v{d} = v{} + 2;\n", d - 1));
        }
    }

    // Access the innermost variable
    src.push_str(&format!("{}v{depth}\n", "  ".repeat(depth + 1)));

    // Close reg scopes
    for d in (1..=depth).rev() {
        if d % 2 == 0 {
            let pad = "  ".repeat(d);
            src.push_str(&format!("{pad}}}\n"));
        }
    }
    src.push_str("}\n");

    let parsed = parse_surface(&src).expect("Parse deeply nested 40-level program");
    let wire = surface_to_wire(&parsed).expect("Lower deeply nested program");
    let lifted = wire_to_surface(&wire).expect("Lift deeply nested program");
    let re_lowered = surface_to_wire(&lifted).expect("Re-lower deeply nested program");

    assert_eq!(
        wire.decls, re_lowered.decls,
        "Deep 40-level nesting must maintain exact de Bruijn isomorphism"
    );
}

#[test]
fn test_adversarial_contract_symbols_topological_dependency() {
    // func_b requires helper_fn(x) > 0; helper_fn is defined after func_b in the input text.
    // CNF sort must detect that func_b depends on helper_fn and sort helper_fn BEFORE func_b.
    let source = r#"mod contract_deps

fn func_b(x: u64) -> u64
  req helper_fn(x) > 0 {
  x + 1
}

fn helper_fn(x: u64) -> u64 {
  x + 10
}
"#;

    let parsed = parse_surface(source).expect("Parse");
    let sorted = sort_declarations_cnf(&parsed.decls);

    assert_eq!(sorted[0].name(), Some("helper_fn"));
    assert_eq!(sorted[1].name(), Some("func_b"));
}

// =========================================================================
// 7. Bug Reproductions & Empirical Failure Mode Demonstrations
// =========================================================================

// 7. Remediated Tests & Invariant Verifications
// =========================================================================

#[test]
fn test_remediated_ret_keyword_in_ensures_parses_cleanly() {
    let source = r#"mod bug_demo
fn add_positive(x: u64, y: u64) -> u64
  ens ret > 0 {
  x + y
}
"#;

    let res = parse_surface(source);
    assert!(
        res.is_ok(),
        "parse_surface must succeed on standard 'ens ret > 0' postcondition: {:?}",
        res.err()
    );
    let parsed = res.unwrap();
    match &parsed.decls[0] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(f.ensures.len(), 1);
            match &f.ensures[0] {
                axiom_codec::parser::SurfaceExpr::Binary { op, lhs, rhs } => {
                    assert_eq!(op, ">");
                    assert_eq!(**lhs, axiom_codec::parser::SurfaceExpr::Var("ret".into()));
                    assert_eq!(**rhs, axiom_codec::parser::SurfaceExpr::ConstU64(0));
                }
                other => panic!("Expected Binary expr in ensures, got: {other:?}"),
            }
        }
        _ => panic!("Expected Func declaration"),
    }
}

#[test]
fn test_remediated_wire_lift_format_parse_roundtrip_succeeds_for_ret_contracts() {
    let wire_func = WireFunc {
        name: "foo".into(),
        params: vec!["u64".into()],
        param_borrows: vec![false],
        ret_type: "u64".into(),
        effects: vec![],
        requires: vec![],
        ensures: vec![WireExpr::Binary(
            ">".into(),
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::ConstU64(0)),
        )],
        body: WireExpr::Add(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstU64(1)),
        ),
    };
    let wire_mod = WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    // 1. Lift Wire -> Surface succeeds
    let surface_mod = wire_to_surface(&wire_mod).expect("Lifting wire to surface should succeed");

    // 2. Format Surface -> CNF succeeds
    let cnf_str = format_cnf(&surface_mod);
    assert!(cnf_str.contains("ens ret > 0"));

    // 3. Parse CNF -> Surface SUCCEEDS
    let parse_res = parse_surface(&cnf_str);
    assert!(
        parse_res.is_ok(),
        "parse_surface must succeed on CNF formatted from WireModule with 'ret' postcondition: {:?}",
        parse_res.err()
    );

    // 4. Re-lowering to wire preserves declarations
    let re_lowered = surface_to_wire(&parse_res.unwrap()).expect("Re-lowering to wire must succeed");
    assert_eq!(
        wire_mod.decls, re_lowered.decls,
        "Declarations must match after CNF roundtrip"
    );
}

#[test]
fn test_remediated_unbound_variable_in_assign_mut_returns_error() {
    let mut env = LexicalEnv::new();
    env.push("valid_x"); // valid_x is Var(0)

    let expr = axiom_codec::parser::SurfaceExpr::AssignMut {
        target: "completely_unbound_variable".into(),
        val: Box::new(axiom_codec::parser::SurfaceExpr::ConstU64(99)),
        body: Box::new(axiom_codec::parser::SurfaceExpr::Var("valid_x".into())),
    };

    let res = lower_expr(&expr, &mut env);
    assert!(res.is_err(), "Lowering unbound variable in AssignMut must error");
    let diag = res.unwrap_err();
    assert_eq!(diag.error_code, "E0103_UNDEFINED_IDENTIFIER");
}

#[test]
fn test_remediated_unbound_variable_in_dup_drop_returns_error() {
    let mut env = LexicalEnv::new();
    env.push("my_val"); // Var(0)

    let dup_expr = axiom_codec::parser::SurfaceExpr::Dup("non_existent_var".into());
    let drop_expr = axiom_codec::parser::SurfaceExpr::Drop("non_existent_var".into());
    let drop_reuse_expr = axiom_codec::parser::SurfaceExpr::DropReuse("non_existent_var".into());

    let res_dup = lower_expr(&dup_expr, &mut env);
    assert!(res_dup.is_err());
    assert_eq!(res_dup.unwrap_err().error_code, "E0103_UNDEFINED_IDENTIFIER");

    let res_drop = lower_expr(&drop_expr, &mut env);
    assert!(res_drop.is_err());
    assert_eq!(res_drop.unwrap_err().error_code, "E0103_UNDEFINED_IDENTIFIER");

    let res_dr = lower_expr(&drop_reuse_expr, &mut env);
    assert!(res_dr.is_err());
    assert_eq!(res_dr.unwrap_err().error_code, "E0103_UNDEFINED_IDENTIFIER");
}

#[test]
fn test_remediated_reuse_parsed_as_surface_expr_reuse() {
    let source = r#"mod reuse_bug
fn test_reuse(tok: u64) -> unit {
  reuse(tok, Node { 42 })
}
"#;

    let parsed = parse_surface(source).expect("Parse surface");
    match &parsed.decls[0] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            match &f.body {
                axiom_codec::parser::SurfaceExpr::Reuse { token, ctor, args } => {
                    assert_eq!(token, "tok");
                    assert_eq!(ctor, "Node");
                    assert_eq!(args.len(), 1);
                }
                other => panic!("Expected SurfaceExpr::Reuse, got: {other:?}"),
            }
        }
        _ => panic!("Expected Func declaration"),
    }
}

#[test]
fn test_tri_regime_roundtrip_ensures_ret_contract() {
    let surface_source = r#"mod tri_regime_ret

fn foo() -> u64
  ens ret > 0 {
  1
}
"#;

    // 1. Regime A (Surface): Parse surface source to SurfaceModule
    let surface_mod_1 = parse_surface(surface_source).expect("Surface parse must succeed");

    // Verify ensures clause contains SurfaceExpr::Binary(">", Var("ret"), ConstU64(0))
    match &surface_mod_1.decls[0] {
        axiom_codec::parser::SurfaceDecl::Func(f) => {
            assert_eq!(f.name, "foo");
            assert_eq!(f.ensures.len(), 1);
            match &f.ensures[0] {
                axiom_codec::parser::SurfaceExpr::Binary { op, lhs, rhs } => {
                    assert_eq!(op, ">");
                    assert_eq!(**lhs, axiom_codec::parser::SurfaceExpr::Var("ret".into()));
                    assert_eq!(**rhs, axiom_codec::parser::SurfaceExpr::ConstU64(0));
                }
                other => panic!("Expected Binary expr in ensures, got: {other:?}"),
            }
        }
        _ => panic!("Expected Func declaration"),
    }

    // 2. T_{A -> B}: Lower Surface AST to Wire IR (Regime B)
    let wire_mod_1 = surface_to_wire(&surface_mod_1).expect("T_{A -> B} lowering must succeed");

    // Verify Wire IR has FreeVar("ret") in ensures clause
    match &wire_mod_1.decls[0] {
        WireDecl::Func(f) => {
            assert_eq!(f.name, "foo");
            assert_eq!(f.ensures.len(), 1);
            match &f.ensures[0] {
                WireExpr::Binary(op, lhs, rhs) => {
                    assert_eq!(op, ">");
                    assert_eq!(**lhs, WireExpr::FreeVar("ret".into()));
                    assert_eq!(**rhs, WireExpr::ConstU64(0));
                }
                other => panic!("Expected Binary in wire ensures, got: {other:?}"),
            }
        }
        _ => panic!("Expected Func in wire"),
    }

    // 3. Regime B (S-expression): Serialize Wire IR to Wire S-expression string
    let sexpr_str = format_wire_sexpr(&wire_mod_1);
    assert!(sexpr_str.contains("(ens (bin \">\" (free_var \"ret\") (const_u64 0)))"));

    // 4. Parse Wire S-expression string back to Wire IR
    let wire_mod_from_sexpr = parse_wire_sexpr(&sexpr_str).expect("Wire S-expr parse must succeed");
    assert_eq!(wire_mod_1.decls, wire_mod_from_sexpr.decls, "S-expression roundtrip must be lossless");

    // 5. Regime B (BinWire): Encode Wire IR to BinWire v0.2 binary opcode payload
    let binwire_bytes = encode_binwire(&wire_mod_1).expect("BinWire encoding must succeed");
    assert_eq!(&binwire_bytes[0..4], &BINWIRE_MAGIC);
    assert_eq!(binwire_bytes[5], 0x02); // BinWire v0.2 on concrete module

    // 6. Decode BinWire v0.2 binary payload back to Wire IR
    let wire_mod_from_binwire = decode_binwire(&binwire_bytes).expect("BinWire decoding must succeed");
    assert_eq!(wire_mod_1.decls, wire_mod_from_binwire.decls, "BinWire v0.2 roundtrip must be lossless");

    // 7. T_{B -> A}: Lift Wire IR back to Surface AST
    let surface_mod_2 = wire_to_surface(&wire_mod_from_binwire).expect("T_{B -> A} lifting must succeed");

    // 8. Format Surface AST to Canonical Normal Form (CNF)
    let cnf_str = format_cnf(&surface_mod_2);
    assert!(cnf_str.contains("ens ret > 0"));

    // 9. Reparse CNF string to Surface AST
    let surface_mod_3 = parse_surface(&cnf_str).expect("Reparsing CNF output must succeed");

    // 10. Re-lower to Wire IR and verify exact alpha-isomorphism:
    // T_{B -> A}(T_{A -> B}(P)) ==_alpha P
    let wire_mod_relowered = surface_to_wire(&surface_mod_3).expect("Re-lowering to wire must succeed");
    assert_eq!(
        wire_mod_1.decls, wire_mod_relowered.decls,
        "Full Tri-Regime Roundtrip Isomorphism T_{{B->A}}(T_{{A->B}}(P)) ==_alpha P failed!"
    );
    assert_eq!(
        wire_mod_1.hash, wire_mod_relowered.hash,
        "Module BLAKE3 cryptographic digests must match across tri-regime roundtrip"
    );
}

