use axiom_codec::isomorphism::{lift_expr, lower_expr, LexicalEnv};
use axiom_codec::wire::WireExpr;
use proptest::prelude::*;

fn arb_wire_expr(depth: usize, max_depth: usize) -> BoxedStrategy<WireExpr> {
    if depth >= max_depth {
        let mut leaves = vec![
            Just(WireExpr::ConstU64(42)).boxed(),
            Just(WireExpr::ConstI64(-7)).boxed(),
            Just(WireExpr::ConstBool(true)).boxed(),
            Just(WireExpr::ConstUnit).boxed(),
            Just(WireExpr::StringLit("test_str".into())).boxed(),
        ];
        if depth > 0 {
            leaves.push((0..depth as u32).prop_map(WireExpr::Var).boxed());
        }
        prop_oneof![
            leaves[0].clone(),
            leaves[1].clone(),
            leaves[2].clone(),
            leaves[3].clone(),
            leaves[4].clone(),
        ]
        .boxed()
    } else {
        prop_oneof![
            // Leaf constants
            Just(WireExpr::ConstU64(100)).boxed(),
            Just(WireExpr::ConstBool(false)).boxed(),
            // Recursive let: increments lexical depth
            (
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth)
            )
                .prop_map(|(val, body)| WireExpr::Let(Box::new(val), Box::new(body)))
                .boxed(),
            // Recursive gamma (if)
            (
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth)
            )
                .prop_map(|(p, t, e)| WireExpr::Gamma(Box::new(p), Box::new(t), Box::new(e)))
                .boxed(),
            // Arithmetic binary ops
            (
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth)
            )
                .prop_map(|(l, r)| WireExpr::Add(Box::new(l), Box::new(r)))
                .boxed(),
            (
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth)
            )
                .prop_map(|(l, r)| WireExpr::Sub(Box::new(l), Box::new(r)))
                .boxed(),
            (
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth)
            )
                .prop_map(|(l, r)| WireExpr::Mul(Box::new(l), Box::new(r)))
                .boxed(),
            (
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth)
            )
                .prop_map(|(l, r)| WireExpr::Le(Box::new(l), Box::new(r)))
                .boxed(),
            (
                arb_wire_expr(depth + 1, max_depth),
                arb_wire_expr(depth + 1, max_depth)
            )
                .prop_map(|(l, r)| WireExpr::Eq(Box::new(l), Box::new(r)))
                .boxed(),
        ]
        .boxed()
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(250))]

    #[test]
    fn prop_wire_isomorphism_roundtrip(wire in arb_wire_expr(0, 5)) {
        // 1. Lift Wire -> Surface: T_{B -> A}
        let surface = lift_expr(&wire, 0);

        // 2. Lower Surface -> Wire: T_{A -> B}
        let mut env = LexicalEnv::new();
        let roundtrip = lower_expr(&surface, &mut env).expect("Lowering must succeed");

        // 3. Assert mathematical equality: T_{A -> B}(T_{B -> A}(Q)) == Q
        prop_assert_eq!(wire, roundtrip);
    }

    #[test]
    fn prop_blake3_hash_invariance(wire in arb_wire_expr(0, 5)) {
        let surface = lift_expr(&wire, 0);
        let mut env = LexicalEnv::new();
        let roundtrip = lower_expr(&surface, &mut env).expect("Lowering must succeed");

        let mut b1 = Vec::new();
        axiom_codec::binwire::codec::encode_expr(&wire, &mut b1);
        let mut b2 = Vec::new();
        axiom_codec::binwire::codec::encode_expr(&roundtrip, &mut b2);

        let hash_original = blake3::hash(&b1);
        let hash_roundtrip = blake3::hash(&b2);
        prop_assert_eq!(hash_original, hash_roundtrip);
    }

    #[test]
    fn prop_wire_sexpr_roundtrip(wire in arb_wire_expr(0, 5)) {
        let mut sexpr = String::new();
        axiom_codec::wire::format_expr_sexpr(&wire, &mut sexpr, 0);
        let parsed = axiom_codec::wire::parse_wire_expr(&sexpr).expect("Wire S-expr must parse cleanly");
        prop_assert_eq!(wire, parsed);
    }
}
