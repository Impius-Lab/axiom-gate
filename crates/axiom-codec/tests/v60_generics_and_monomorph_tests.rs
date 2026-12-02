#![forbid(unsafe_code)]

use axiom_codec::binwire::{
    decode_binwire, encode_binwire, encode_binwire_v04, BINWIRE_MAGIC, BINWIRE_VERSION_MAJOR,
    BINWIRE_VERSION_MINOR_V04, HEADER_SIZE,
};
use axiom_codec::cnf_format::format_cnf;
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::monomorphize::{monomorphize_surface_module, MAX_MONOMORPH_DEPTH};
use axiom_codec::parser::{parse_surface, SurfaceDecl, SurfaceExpr};
use axiom_codec::wire::{format_wire_sexpr, parse_wire_sexpr, WireDecl};

#[test]
fn test_v60_generics_surface_wire_binwire_v04_bijection_and_lt_disambiguation() {
    let src = r#"
mod generics_bijection_v60
use axiom_std

type Option<T> = None | Some { val: T }
type Result<T, E> = Ok { val: T } | Err { err: E }
type Pair<A, B> = { fst: A, snd: B }

fn option_unwrap_or<T>(opt: Option<T>, default: T) -> T with [pure] {
  match opt {
    case None => default,
    case Some { val } => val,
  }
}

fn pair_swap<A, B>(p: Pair<A, B>) -> Pair<B, A> with [pure] {
  Pair { fst: p.snd, snd: p.fst }
}

fn nested_and_comparisons(
  xs: &[Option<u64>],
  pairs: &mut [Pair<u64, u64>],
  a: u64,
  b: u64
) -> Result<Pair<u64, bool>, u64> with [mem]
  req a < b || slice_len(xs) < 100
{
  let some_v = Some<u64> { val: a };
  let none_v = None<u64>;
  let unwrapped = option_unwrap_or<u64>(some_v, 0);
  let fallback = option_unwrap_or<u64>(none_v, b);
  let is_lt = unwrapped < fallback && slice_len(pairs) >= 0;
  if is_lt then {
    Ok<Pair<u64, bool>, u64> { val: Pair<u64, bool> { fst: unwrapped + fallback, snd: is_lt } }
  } else {
    Err<Pair<u64, bool>, u64> { err: fallback }
  }
}
"#;

    let parsed1 = parse_surface(src).expect("v6.0 generic surface module must parse cleanly");
    let cnf1 = format_cnf(&parsed1);
    let parsed2 = parse_surface(&cnf1).expect("CNF formatted generic module must re-parse");
    let cnf2 = format_cnf(&parsed2);
    assert_eq!(cnf1, cnf2, "Generic CNF formatting must be strictly idempotent:\n{cnf1}");

    let wire1 = surface_to_wire(&parsed2).expect("surface_to_wire on generic module must succeed");

    // Wire S-expression roundtrip
    let sexpr = format_wire_sexpr(&wire1);
    assert!(sexpr.contains("(type_params T)"));
    assert!(sexpr.contains("(type_params T E)"));
    assert!(sexpr.contains("(type_args u64)"));
    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("parse_wire_sexpr on generic module");
    assert_eq!(wire1.decls, wire_from_sexpr.decls);
    assert_eq!(wire1.hash, wire_from_sexpr.hash);

    // BinWire v0.4 (0x04) roundtrip on generic module
    let bytes = encode_binwire(&wire1).expect("encode_binwire v0.4 must succeed");
    assert_eq!(&bytes[0..4], &BINWIRE_MAGIC);
    assert_eq!(bytes[4], BINWIRE_VERSION_MAJOR);
    assert_eq!(bytes[5], 0x04);
    assert_eq!(BINWIRE_VERSION_MINOR_V04, 0x04);
    assert_eq!(bytes, encode_binwire_v04(&wire1).unwrap());

    let wire_from_bin = decode_binwire(&bytes).expect("decode_binwire v0.4 must succeed");
    assert_eq!(wire1, wire_from_bin, "BinWire v0.4 roundtrip must be lossless");

    // Lift back to Surface and verify exact alpha-equivalence
    let lifted = wire_to_surface(&wire_from_bin).expect("wire_to_surface must succeed");
    let lifted_cnf = format_cnf(&lifted);
    let reparsed = parse_surface(&lifted_cnf).expect("Lifted generic CNF must re-parse");
    let wire_relowered = surface_to_wire(&reparsed).expect("Re-lowering lifted generic module");
    assert_eq!(wire1, wire_relowered);
}

#[test]
fn test_v60_binwire_backward_compat_v01_v02_v03() {
    for minor in [0x01u8, 0x02u8, 0x03u8] {
        let mut payload = Vec::new();
        payload.push(0x01); // OP_MODULE
        payload.extend_from_slice(&1u32.to_le_bytes()); // 1 decl
        payload.push(0x02); // OP_FUNC (no type_params in v0.1..v0.3!)
        payload.extend_from_slice(&6u32.to_le_bytes());
        payload.extend_from_slice(b"inc_fn");
        payload.extend_from_slice(&1u32.to_le_bytes()); // 1 param
        payload.extend_from_slice(&3u32.to_le_bytes());
        payload.extend_from_slice(b"u64");
        if minor >= 0x02 {
            payload.push(0); // borrow = false
        }
        payload.extend_from_slice(&3u32.to_le_bytes());
        payload.extend_from_slice(b"u64");
        payload.extend_from_slice(&1u32.to_le_bytes()); // 1 effect
        payload.extend_from_slice(&4u32.to_le_bytes());
        payload.extend_from_slice(b"pure");
        if minor >= 0x02 {
            payload.extend_from_slice(&0u32.to_le_bytes()); // 0 reqs
            payload.extend_from_slice(&0u32.to_le_bytes()); // 0 enss
        }
        // body: Call("helper", [Var(0)]) using pre-v0.4 OP_CALL (no type_args!)
        payload.push(0x30); // OP_CALL
        payload.extend_from_slice(&6u32.to_le_bytes());
        payload.extend_from_slice(b"helper");
        payload.extend_from_slice(&1u32.to_le_bytes()); // 1 arg
        payload.push(0x10); // OP_VAR
        payload.extend_from_slice(&0u32.to_le_bytes());

        let digest = *blake3::hash(&payload).as_bytes();
        let mut buf = Vec::with_capacity(HEADER_SIZE + payload.len());
        buf.extend_from_slice(&BINWIRE_MAGIC);
        buf.push(0x00);
        buf.push(minor);
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(&digest);
        buf.extend_from_slice(&payload);

        let decoded = decode_binwire(&buf)
            .unwrap_or_else(|e| panic!("Legacy BinWire v0.{minor} must decode cleanly: {e:?}"));
        assert_eq!(decoded.decls.len(), 1);
        match &decoded.decls[0] {
            WireDecl::Func(f) => {
                assert_eq!(f.name, "inc_fn");
                assert_eq!(f.params, vec!["u64"]);
            }
            _ => panic!("Expected Func"),
        }
    }
}

#[test]
fn test_v60_monomorphizer_inference_slice_intrinsics_and_optionu64_coexistence() {
    let src = r#"
mod mono_std_test
use axiom_std

type OptionU64 = None | Some { val: u64 }
type Option<T> = None | Some { val: T }
type Result<T, E> = Ok { val: T } | Err { err: E }
type Pair<A, B> = { fst: A, snd: B }

fn option_is_some<T>(opt: Option<T>) -> bool with [pure] {
  match opt {
    case None => false,
    case Some { val: _ } => true,
  }
}

fn option_unwrap_or<T>(opt: Option<T>, default: T) -> T with [pure] {
  match opt {
    case None => default,
    case Some { val } => val,
  }
}

fn result_unwrap_or<T, E>(res: Result<T, E>, default: T) -> T with [pure] {
  match res {
    case Ok { val } => val,
    case Err { err: _ } => default,
  }
}

fn pair_swap<A, B>(p: Pair<A, B>) -> Pair<B, A> with [pure]
  ens ret.fst == p.snd && ret.snd == p.fst
{
  Pair { fst: p.snd, snd: p.fst }
}

fn slice_head_opt<T>(xs: &[T]) -> Option<T> with [pure] {
  if slice_len(xs) == 0 then None else Some { val: slice_get(xs, 0) }
}

fn legacy_option_u64(flag: bool, x: u64) -> OptionU64 with [pure] {
  if flag then Some { val: x } else None
}

fn concrete_entry(xs: &[u64], flag: bool) -> u64 with [pure] {
  let head = slice_head_opt(xs);
  let v1 = option_unwrap_or(head, 42);
  let empty_inferred = None;
  let v2 = option_unwrap_or(empty_inferred, 7);
  let p = pair_swap(Pair { fst: v1, snd: flag });
  let r: Result<u64, bool> = if p.fst then Ok { val: p.snd + v2 } else Err { err: false };
  let legacy = legacy_option_u64(flag, 5);
  let legacy_v = match legacy {
    case None => 0,
    case Some { val } => val,
  };
  result_unwrap_or(r, 0) + legacy_v
}
"#;

    let parsed = parse_surface(src).expect("Combined std_generic + OptionU64 module must parse");
    let mono = monomorphize_surface_module(&parsed).expect("Monomorphization must succeed");

    // Every remaining declaration must have empty `type_params`
    for d in &mono.decls {
        assert!(
            d.type_params().is_empty(),
            "Monomorphized decl still has type_params: {d:?}"
        );
    }

    let decl_names: Vec<&str> = mono.decls.iter().filter_map(|d| d.name()).collect();
    assert!(decl_names.contains(&"Option__inst__u64"), "got: {decl_names:?}");
    assert!(
        decl_names.contains(&"option_unwrap_or__inst__u64"),
        "got: {decl_names:?}"
    );
    assert!(
        decl_names.contains(&"slice_head_opt__inst__u64"),
        "got: {decl_names:?}"
    );
    assert!(
        decl_names.contains(&"OptionU64"),
        "Concrete OptionU64 must be preserved: {decl_names:?}"
    );
    // Unreferenced `option_is_some` should not be instantiated
    assert!(
        !decl_names.iter().any(|n| n.starts_with("option_is_some")),
        "Demand-driven monomorphizer must omit unreferenced generic fns: {decl_names:?}"
    );

    // Check `Some__inst__u64` and `slice_get_u64` inside `slice_head_opt__inst__u64`
    let mono_cnf = format_cnf(&mono);
    assert!(mono_cnf.contains("Some__inst__u64"), "CNF:\n{mono_cnf}");
    assert!(mono_cnf.contains("None__inst__u64"), "CNF:\n{mono_cnf}");
    assert!(mono_cnf.contains("slice_get_u64("), "CNF:\n{mono_cnf}");

    // Monomorphized module must roundtrip through CNF -> parse_surface -> surface_to_wire cleanly
    let reparsed = parse_surface(&mono_cnf).expect("Monomorphized CNF must re-parse cleanly");
    let wire = surface_to_wire(&reparsed).expect("Monomorphized module must lower to Wire IR");
    let lifted = wire_to_surface(&wire).expect("Monomorphized Wire IR must lift back cleanly");
    assert_eq!(surface_to_wire(&lifted).unwrap(), wire);
}

#[test]
fn test_v60_monomorphizer_fast_path_polymorphic_cycle_and_arity_errors() {
    assert_eq!(MAX_MONOMORPH_DEPTH, 16);

    // 1. Fast-path identity on concrete module
    let concrete = parse_surface("mod m\nfn id(x: u64) -> u64 with [pure] { x }\n").unwrap();
    let fast = monomorphize_surface_module(&concrete).unwrap();
    assert_eq!(concrete, fast);

    // 2. Non-regular expanding polymorphic type cycle -> E0109_POLYMORPHIC_INSTANTIATION_CYCLE
    let poly_cycle_src = r#"
mod cycle_test
type Pair<A, B> = { fst: A, snd: B }
type Loop<T> = Empty | Box { inner: Loop<Pair<T, T>> }
fn trigger(x: Loop<u64>) -> u64 with [pure] { 0 }
"#;
    let poly_mod = parse_surface(poly_cycle_src).expect("Non-regular recursive type parses");
    let err_cycle = monomorphize_surface_module(&poly_mod)
        .expect_err("Loop<T> -> Loop<Pair<T, T>> must fail with E0109");
    assert_eq!(err_cycle.error_code, "E0109_POLYMORPHIC_INSTANTIATION_CYCLE");

    // Also verify function-level non-regular polymorphic recursion -> E0109
    let fn_cycle_src = r#"
mod fn_cycle_test
type Pair<A, B> = { fst: A, snd: B }
fn blowup<T>(x: T) -> u64 with [pure] {
  blowup(Pair { fst: x, snd: x })
}
fn main() -> u64 with [pure] {
  blowup(1)
}
"#;
    let fn_cycle_mod = parse_surface(fn_cycle_src).unwrap();
    let err_fn_cycle = monomorphize_surface_module(&fn_cycle_mod)
        .expect_err("Polymorphic function blowup must fail with E0109");
    assert_eq!(
        err_fn_cycle.error_code,
        "E0109_POLYMORPHIC_INSTANTIATION_CYCLE"
    );

    // 3. Wrong type arity -> E0108_GENERIC_TYPE_ARITY_MISMATCH
    let bad_arity_src = r#"
mod arity_test
type Option<T> = None | Some { val: T }
fn bad(x: Option<u64, bool>) -> u64 with [pure] { 0 }
"#;
    let bad_arity_mod = parse_surface(bad_arity_src).unwrap();
    let err_arity = monomorphize_surface_module(&bad_arity_mod).unwrap_err();
    assert_eq!(err_arity.error_code, "E0108_GENERIC_TYPE_ARITY_MISMATCH");

    // 4. Unbound type variable -> E0108_GENERIC_TYPE_ARITY_MISMATCH
    let unbound_tp_src = r#"
mod unbound_tp
fn bad<T>(x: U) -> T with [pure] { x }
"#;
    let unbound_mod = parse_surface(unbound_tp_src).unwrap();
    let err_unbound = monomorphize_surface_module(&unbound_mod).unwrap_err();
    assert_eq!(err_unbound.error_code, "E0108_GENERIC_TYPE_ARITY_MISMATCH");

    // Ensure explicit call type_args AST field is populated before monomorphization
    let explicit_call = parse_surface(
        "mod c\ntype Option<T> = None | Some { val: T }\nfn f<T>(x: T) -> T { x }\nfn g() -> u64 { f<u64>(9) }\n",
    )
    .unwrap();
    let g_fn = explicit_call
        .decls
        .iter()
        .find_map(|d| match d {
            SurfaceDecl::Func(f) if f.name == "g" => Some(f),
            _ => None,
        })
        .unwrap();
    assert!(matches!(
        &g_fn.body,
        SurfaceExpr::Call { func, type_args, .. } if func == "f" && type_args == &vec!["u64".to_string()]
    ));
}
