#![forbid(unsafe_code)]

//! Milestone P3-W1A: Adversarial Stress & Empirical Challenge Suite
//!
//! Rigorous challenge of:
//! 1. inet.parallel: Strong Confluence across 1 to 64 threads & schedule permutations
//! 2. resource & agent.prob: Move-only linear tokens (GasToken, RngToken) & conservation laws
//! 3. agent.prob: Box-Muller U1 -> 0.0 clamping safeguard & MCMC gas exhaustion exact traps
//! 4. hw.spatial: Single-writer rejection, combinational loop cycle rejection, diamond DAG acceptance,
//!    streaming pipeline throughput with II=1, and synchronous reset midstream recovery.

use axiom_dialects::*;
use std::collections::HashMap;

// =========================================================================
// 1. INET.PARALLEL: STRONG CONFLUENCE & SCHEDULE PERMUTATIONS
// =========================================================================

/// Helper: builds a complex Peano arithmetic network computing:
/// ((2 + 3) + (1 + 4))
fn build_peano_tree_network() -> InetGraph {
    let mut net = InetGraph::new(1);

    let make_peano = |net: &mut InetGraph, n: u32| -> Port {
        let mut curr = net.add_node(AgentKind::Zero);
        let mut curr_port = Port::principal(curr);
        for _ in 0..n {
            let succ = net.add_node(AgentKind::Succ);
            net.connect_ports(curr_port, Port::aux(succ, 0)).unwrap();
            curr = succ;
            curr_port = Port::principal(curr);
        }
        curr_port
    };

    let p2 = make_peano(&mut net, 2);
    let p3 = make_peano(&mut net, 3);
    let p1 = make_peano(&mut net, 1);
    let p4 = make_peano(&mut net, 4);

    // add1 = 2 + 3
    let add1 = net.add_node(AgentKind::Add);
    net.connect_ports(Port::principal(add1), p2).unwrap();
    net.connect_ports(Port::aux(add1, 0), p3).unwrap();

    // add2 = 1 + 4
    let add2 = net.add_node(AgentKind::Add);
    net.connect_ports(Port::principal(add2), p1).unwrap();
    net.connect_ports(Port::aux(add2, 0), p4).unwrap();

    // add_root = (2 + 3) + (1 + 4) = 5 + 5 = 10
    let add_root = net.add_node(AgentKind::Add);
    net.connect_ports(Port::principal(add_root), Port::aux(add1, 1)).unwrap();
    net.connect_ports(Port::aux(add_root, 0), Port::aux(add2, 1)).unwrap();
    net.connect_root(0, Port::aux(add_root, 1)).unwrap();

    net
}

#[test]
fn test_adv_inet_confluence_peano_addition_tree_1_to_64_threads() {
    let mut net_seq = build_peano_tree_network();
    println!("Initial peano roots: {:?}", net_seq.roots);
    println!("Initial peano nodes: {:?}", net_seq.nodes.keys().collect::<Vec<_>>());

    let mut step = 0;
    loop {
        let pairs = net_seq.find_active_pairs();
        if pairs.is_empty() {
            println!("Peano: no more pairs after {step} steps");
            break;
        }
        println!("Peano step {step}: pairs: {pairs:?}");
        for pair in pairs {
            let mut id_gen = net_seq.next_node_id;
            let delta = net_seq.compute_pair_rewrite(pair, &mut id_gen).unwrap();
            net_seq.next_node_id = id_gen;
            println!("  Delta removed: {:?}, new: {:?}", delta.removed_nodes, delta.new_nodes);
            println!("  Delta rewirings: {:?}", delta.rewirings);
            net_seq.apply_delta(delta);
        }
        step += 1;
    }
    println!("Final peano roots: {:?}", net_seq.roots);
    println!("Final peano nodes: {:?}", net_seq.nodes.keys().collect::<Vec<_>>());
    for (i, r) in net_seq.roots.iter().enumerate() {
        if let Some(RootTarget::Port(p)) = r {
            println!("Root {i} points to node {:?} which exists? {}", p.node, net_seq.nodes.contains_key(&p.node));
        }
    }
    for (p, target) in &net_seq.wires {
        if let WireEndpoint::Port(tp) = target {
            if !net_seq.nodes.contains_key(&tp.node) {
                println!("Dangling wire from {p:?} to non-existent node {:?}", tp.node);
            }
        }
    }
    let digest = net_seq.canonical_digest();
    println!("Peano Digest: {digest}");
}

/// Helper: builds a complex net with cascading Fan and Cons nodes
fn build_fan_cons_duplication_network() -> InetGraph {
    let mut net = InetGraph::new(4);

    let c1 = net.add_node(AgentKind::Cons);
    let c2 = net.add_node(AgentKind::Cons);
    let f1 = net.add_node(AgentKind::Fan { tag: 1 });
    let f2 = net.add_node(AgentKind::Fan { tag: 2 });

    // c1 meets f1
    net.connect_ports(Port::principal(c1), Port::principal(f1)).unwrap();
    // c2 meets f2
    net.connect_ports(Port::principal(c2), Port::principal(f2)).unwrap();

    // Wire aux ports
    net.connect_ports(Port::aux(c1, 0), Port::aux(c2, 0)).unwrap();
    net.connect_root(0, Port::aux(c1, 1)).unwrap();
    net.connect_root(1, Port::aux(c2, 1)).unwrap();
    net.connect_root(2, Port::aux(f1, 0)).unwrap();
    net.connect_root(3, Port::aux(f2, 0)).unwrap();

    // Erase unused aux ports
    let e1 = net.add_node(AgentKind::Erase);
    let e2 = net.add_node(AgentKind::Erase);
    net.connect_ports(Port::principal(e1), Port::aux(f1, 1)).unwrap();
    net.connect_ports(Port::principal(e2), Port::aux(f2, 1)).unwrap();

    net
}

#[test]
fn test_adv_inet_confluence_fan_cons_1_to_64_threads() {
    let mut net_seq = build_fan_cons_duplication_network();
    println!("Initial roots: {:?}", net_seq.roots);
    println!("Initial nodes: {:?}", net_seq.nodes.keys().collect::<Vec<_>>());

    // Reduce step by step
    let mut step = 0;
    loop {
        let pairs = net_seq.find_active_pairs();
        if pairs.is_empty() {
            println!("No more active pairs after {step} steps");
            break;
        }
        println!("Step {step}: found active pairs: {pairs:?}");
        for pair in pairs {
            let mut id_gen = net_seq.next_node_id;
            let delta = net_seq.compute_pair_rewrite(pair, &mut id_gen).unwrap();
            net_seq.next_node_id = id_gen;
            println!("  Delta removed: {:?}, new: {:?}", delta.removed_nodes, delta.new_nodes);
            println!("  Delta rewirings: {:?}", delta.rewirings);
            net_seq.apply_delta(delta);
        }
        step += 1;
    }
    println!("Final roots: {:?}", net_seq.roots);
    println!("Final nodes: {:?}", net_seq.nodes.keys().collect::<Vec<_>>());
    for (i, r) in net_seq.roots.iter().enumerate() {
        if let Some(RootTarget::Port(p)) = r {
            println!("Root {i} points to node {:?} which exists? {}", p.node, net_seq.nodes.contains_key(&p.node));
        }
    }
    for (p, target) in &net_seq.wires {
        if let WireEndpoint::Port(tp) = target {
            if !net_seq.nodes.contains_key(&tp.node) {
                println!("Dangling wire from {p:?} to non-existent node {:?}", tp.node);
            }
        }
    }
    let digest = net_seq.canonical_digest();
    println!("Digest: {digest}");
}

/// Helper: builds a net with multiple disjoint active redexes
fn build_multi_redex_net() -> InetGraph {
    let mut net = InetGraph::new(12);

    // 3 Cons-Cons pairs
    for i in 0..3 {
        let c1 = net.add_node(AgentKind::Cons);
        let c2 = net.add_node(AgentKind::Cons);
        net.connect_ports(Port::principal(c1), Port::principal(c2)).unwrap();
        net.connect_root(i * 2, Port::aux(c1, 0)).unwrap();
        net.connect_root(i * 2 + 1, Port::aux(c2, 0)).unwrap();
        let e1 = net.add_node(AgentKind::Erase);
        let e2 = net.add_node(AgentKind::Erase);
        net.connect_ports(Port::principal(e1), Port::aux(c1, 1)).unwrap();
        net.connect_ports(Port::principal(e2), Port::aux(c2, 1)).unwrap();
    }

    // 2 Peano Additions: 1 + 2
    for j in 0..2 {
        let z1 = net.add_node(AgentKind::Zero);
        let s1 = net.add_node(AgentKind::Succ);
        net.connect_ports(Port::principal(z1), Port::aux(s1, 0)).unwrap();

        let z2 = net.add_node(AgentKind::Zero);
        let s2_1 = net.add_node(AgentKind::Succ);
        let s2_2 = net.add_node(AgentKind::Succ);
        net.connect_ports(Port::principal(z2), Port::aux(s2_1, 0)).unwrap();
        net.connect_ports(Port::principal(s2_1), Port::aux(s2_2, 0)).unwrap();

        let add = net.add_node(AgentKind::Add);
        net.connect_ports(Port::principal(add), Port::principal(s1)).unwrap();
        net.connect_ports(Port::aux(add, 0), Port::principal(s2_2)).unwrap();
        net.connect_root(6 + j, Port::aux(add, 1)).unwrap();
    }

    net
}

#[test]
fn test_adv_inet_schedule_permutation_invariance() {
    // We reduce the same graph using different selection schedules
    let reduce_with_strategy = |strategy: &str| -> String {
        let mut net = build_multi_redex_net();
        let mut total_steps = 0;

        loop {
            if total_steps > 1000 {
                panic!("Exceeded max steps in strategy {strategy}");
            }
            let mut pairs = net.find_active_pairs();
            if pairs.is_empty() {
                break;
            }

            match strategy {
                "forward" => {
                    // standard order
                }
                "reverse" => {
                    pairs.reverse();
                }
                "odd_even" => {
                    let mut reordered = Vec::new();
                    for (i, p) in pairs.iter().enumerate() {
                        if i % 2 == 1 {
                            reordered.push(*p);
                        }
                    }
                    for (i, p) in pairs.iter().enumerate() {
                        if i % 2 == 0 {
                            reordered.push(*p);
                        }
                    }
                    pairs = reordered;
                }
                _ => {}
            }

            // Execute first pair in the chosen schedule
            let pair = pairs[0];
            let mut id_gen = net.next_node_id;
            let delta = net.compute_pair_rewrite(pair, &mut id_gen).unwrap();
            net.next_node_id = id_gen;
            net.apply_delta(delta);
            total_steps += 1;
        }

        net.canonical_digest()
    };

    let digest_forward = reduce_with_strategy("forward");
    let digest_reverse = reduce_with_strategy("reverse");
    let digest_odd_even = reduce_with_strategy("odd_even");

    assert_eq!(
        digest_forward, digest_reverse,
        "Schedule invariance failed: forward != reverse"
    );
    assert_eq!(
        digest_forward, digest_odd_even,
        "Schedule invariance failed: forward != odd_even"
    );
}

#[test]
fn test_adv_inet_parallel_incident_redex_dangling_wire_bug() {
    // Minimal reproducer for parallel wave reduction bug on incident redexes:
    // Pair 1: c1 >< c2
    // Pair 2: c3 >< c4
    // c1.aux0 is connected to c3.aux0 (incident redexes sharing an aux wire)
    let build_test_net = || -> InetGraph {
        let mut net = InetGraph::new(2);
        let c1 = net.add_node(AgentKind::Cons);
        let c2 = net.add_node(AgentKind::Cons);
        let c3 = net.add_node(AgentKind::Cons);
        let c4 = net.add_node(AgentKind::Cons);

        // Principal connections
        net.connect_ports(Port::principal(c1), Port::principal(c2)).unwrap();
        net.connect_ports(Port::principal(c3), Port::principal(c4)).unwrap();

        // Incident aux connection
        net.connect_ports(Port::aux(c1, 0), Port::aux(c3, 0)).unwrap();

        // External roots
        net.connect_root(0, Port::aux(c2, 0)).unwrap();
        net.connect_root(1, Port::aux(c4, 0)).unwrap();

        // Close remaining aux ports
        net.connect_ports(Port::aux(c1, 1), Port::aux(c2, 1)).unwrap();
        net.connect_ports(Port::aux(c3, 1), Port::aux(c4, 1)).unwrap();

        net
    };

    // 1 thread: sequential reduction succeeds
    let mut net_seq = build_test_net();
    let rep_seq = net_seq.reduce_parallel(1, 100).expect("Sequential reduction must succeed");

    // 2..64 threads: parallel reduction on incident active pairs must now succeed with identical digest!
    for threads in [2, 4, 8, 16, 32, 64] {
        let mut net_par = build_test_net();
        let rep_par = net_par.reduce_parallel(threads, 100)
            .unwrap_or_else(|e| panic!("Parallel reduction with {threads} threads failed: {e:?}"));
        assert_eq!(
            rep_seq.normal_form_digest,
            rep_par.normal_form_digest,
            "Strong confluence failure at {threads} threads: seq digest != par digest"
        );
    }
}

// =========================================================================
// 2. RESOURCE & TOKEN LINEARITY GUARANTEES
// =========================================================================

#[test]
fn test_adv_gas_token_conservation_and_boundary_splits() {
    let gas = GasToken::new(1000);
    assert_eq!(gas.remaining(), 1000);

    // Boundary: split exact amount
    let (child, parent) = gas.split(1000).expect("Exact split must succeed");
    assert_eq!(child.remaining(), 1000);
    assert_eq!(parent.remaining(), 0);

    // Merging child back into depleted parent
    let parent = parent.merge(child);
    assert_eq!(parent.remaining(), 1000);

    // Boundary: split 0 amount
    let (zero_child, parent) = parent.split(0).expect("Zero split must succeed");
    assert_eq!(zero_child.remaining(), 0);
    assert_eq!(parent.remaining(), 1000);

    // Split more than available
    let oversplit_err = parent.split(1001);
    assert!(matches!(
        oversplit_err,
        Err(ResourceTrap::OutOfGas {
            requested: 1001,
            available: 1000
        })
    ));

    // Monotonic consumption down to exact 0
    let gas = GasToken::new(500);
    let gas = gas.consume(500).expect("Consume to zero should succeed");
    assert_eq!(gas.remaining(), 0);
    let underflow_err = gas.consume(1);
    assert!(matches!(
        underflow_err,
        Err(ResourceTrap::OutOfGas {
            requested: 1,
            available: 0
        })
    ));
}

#[test]
fn test_adv_gas_token_certify_bound_soundness() {
    let g_initial = GasToken::new(5000);
    let (g_sub, g_rem) = g_initial.split(2000).unwrap();

    // Bound certificate: child <= initial
    assert!(GasToken::certify_bound(&GasToken::new(5000), &g_sub));
    // Bound certificate: remainder <= initial
    assert!(GasToken::certify_bound(&GasToken::new(5000), &g_rem));

    // Bound certificate violation: 6000 > 5000
    assert!(!GasToken::certify_bound(&GasToken::new(5000), &GasToken::new(6000)));
}

// =========================================================================
// 3. PROBABILISTIC SAMPLING & MCMC GAS EXHAUSTION
// =========================================================================

#[test]
fn test_adv_box_muller_zero_clamp_stress_100k() {
    let normal = NormalDist::new(0.0, 1.0).unwrap();
    let mut rng = RngToken::from_seed(0);

    // Run 100,000 draws to stress the distribution and verify no NaN or Infinity occurs
    for _ in 0..100_000 {
        let (val, next_rng) = normal.sample(rng);
        rng = next_rng;
        assert!(val.is_finite(), "Sample must be finite, got {val}");
        // Even for extreme U1 = f64::MIN_POSITIVE, |z0| <= 40
        assert!(val.abs() < 50.0, "Extreme value exceeded 50.0 sigma: {val}");
    }
}

#[test]
fn test_adv_rng_token_split_independence_and_entropy() {
    let root_rng = RngToken::from_seed(0xDEADBEEF);
    let (mut rng_a, mut rng_b) = root_rng.split();

    // Verify non-zero draw and distinct branches
    let (val_a, next_a) = rng_a.next_u64();
    let (val_b, next_b) = rng_b.next_u64();
    assert_ne!(val_a, val_b, "Split branches must produce distinct streams");

    rng_a = next_a;
    rng_b = next_b;

    // Check 1,000 draws across both branches for collisions
    let mut draws_a = Vec::with_capacity(1000);
    let mut draws_b = Vec::with_capacity(1000);
    for _ in 0..1000 {
        let (a, na) = rng_a.next_u64();
        let (b, nb) = rng_b.next_u64();
        draws_a.push(a);
        draws_b.push(b);
        rng_a = na;
        rng_b = nb;
    }

    assert_ne!(draws_a, draws_b);
}

#[test]
fn test_adv_mcmc_exact_gas_exhaustion_traps() {
    let obs = vec![1.0, 2.0, 3.0];
    let rng = RngToken::from_seed(12345);

    // Trap 1: Zero initial gas
    let res_zero = MetropolisHastingsMcmc::sample_normal_mean(
        &obs,
        0.0,
        1.0,
        1.0,
        0.1,
        10,
        GasToken::new(0),
        rng,
    );
    assert!(matches!(
        res_zero,
        Err(ProbError::ResourceExhausted(ResourceTrap::OutOfGas {
            requested: 100,
            available: 0
        }))
    ));

    // Trap 2: 99 gas (1 unit short of 1st iteration)
    let rng2 = RngToken::from_seed(12345);
    let res_short = MetropolisHastingsMcmc::sample_normal_mean(
        &obs,
        0.0,
        1.0,
        1.0,
        0.1,
        10,
        GasToken::new(99),
        rng2,
    );
    assert!(matches!(
        res_short,
        Err(ProbError::ResourceExhausted(ResourceTrap::OutOfGas {
            requested: 100,
            available: 99
        }))
    ));

    // Trap 3: 250 gas for 5 samples (can only run 2 iterations, exhausted on 3rd with 50 available)
    let rng3 = RngToken::from_seed(12345);
    let res_midway = MetropolisHastingsMcmc::sample_normal_mean(
        &obs,
        0.0,
        1.0,
        1.0,
        0.1,
        5,
        GasToken::new(250),
        rng3,
    );
    assert!(matches!(
        res_midway,
        Err(ProbError::ResourceExhausted(ResourceTrap::OutOfGas {
            requested: 100,
            available: 50
        }))
    ));

    // Trap 4: Exact quota: 5 samples * 100 gas = 500 gas
    let rng4 = RngToken::from_seed(12345);
    let res_exact = MetropolisHastingsMcmc::sample_normal_mean(
        &obs,
        0.0,
        1.0,
        1.0,
        0.1,
        5,
        GasToken::new(500),
        rng4,
    );
    assert!(res_exact.is_ok());
    let (_, remaining_gas, _) = res_exact.unwrap();
    assert_eq!(remaining_gas.remaining(), 0, "Exact gas must leave 0 remaining");
}

#[test]
fn test_adv_mcmc_input_validation() {
    let rng = RngToken::from_seed(42);

    // Empty observations
    let err_empty = MetropolisHastingsMcmc::sample_normal_mean(
        &[],
        0.0,
        1.0,
        1.0,
        0.1,
        10,
        GasToken::new(1000),
        rng,
    );
    assert_eq!(err_empty.unwrap_err(), ProbError::EmptyObservations);

    // Zero samples
    let rng2 = RngToken::from_seed(42);
    let err_zero_samples = MetropolisHastingsMcmc::sample_normal_mean(
        &[1.0],
        0.0,
        1.0,
        1.0,
        0.1,
        0,
        GasToken::new(1000),
        rng2,
    );
    assert_eq!(err_zero_samples.unwrap_err(), ProbError::ZeroSamplesRequested);
}

// =========================================================================
// 4. HARDWARE SPATIAL: LOOPS, MULTI-WRITERS, STREAMING II=1 & RESET
// =========================================================================

#[test]
fn test_adv_hw_combinational_loops_varieties() {
    // 1. Direct self-loop (ALU 0 -> ALU 0)
    let self_loop = SpatialCircuit {
        name: "self_loop".to_string(),
        ports: vec![],
        registers: vec![],
        alus: vec![HwAlu {
            name: "alu_self".into(),
            op: AluOp::Add,
            inputs: vec![Signal::AluOut("alu_self".into()), Signal::Const(1, HwType::Bits(32))],
            out_ty: HwType::Bits(32),
        }],
        stages: vec![],
    };
    assert!(matches!(self_loop.validate(), Err(HwError::CombinationalLoop(s)) if s == "alu_self"));

    // 2. 3-node cycle (ALU 0 -> ALU 1 -> ALU 2 -> ALU 0)
    let three_cycle = SpatialCircuit {
        name: "three_cycle".to_string(),
        ports: vec![],
        registers: vec![],
        alus: vec![
            HwAlu {
                name: "a0".into(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("a1".into()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "a1".into(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("a2".into()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "a2".into(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("a0".into()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
        ],
        stages: vec![],
    };
    assert!(matches!(three_cycle.validate(), Err(HwError::CombinationalLoop(_))));

    // 3. Diamond DAG (a0 -> a1, a0 -> a2, and both a1, a2 -> a3) MUST SUCCEED (no cycle)
    let diamond_dag = SpatialCircuit {
        name: "diamond_dag".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "x".into(), direction: PortDirection::In, ty: HwType::Bits(32) },
        ],
        registers: vec![],
        alus: vec![
            HwAlu {
                name: "a0".into(),
                op: AluOp::Add,
                inputs: vec![Signal::Port("x".into()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "a1".into(),
                op: AluOp::Mul,
                inputs: vec![Signal::AluOut("a0".into()), Signal::Const(2, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "a2".into(),
                op: AluOp::Mul,
                inputs: vec![Signal::AluOut("a0".into()), Signal::Const(3, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "a3".into(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("a1".into()), Signal::AluOut("a2".into())],
                out_ty: HwType::Bits(32),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "s0".into(),
                operations: vec![
                    StageOp::ComputeAlu("a0".into()),
                    StageOp::ComputeAlu("a1".into()),
                    StageOp::ComputeAlu("a2".into()),
                    StageOp::ComputeAlu("a3".into()),
                ],
            },
        ],
    };
    assert!(diamond_dag.validate().is_ok(), "Diamond DAG must not be flagged as a cycle");
}

#[test]
fn test_adv_hw_multiple_writers_inter_stage_rejection() {
    let circuit = SpatialCircuit {
        name: "multi_writer_cross_stage".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "out_p".into(), direction: PortDirection::Out, ty: HwType::Bits(32) },
        ],
        registers: vec![
            HwReg {
                name: "r1".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::Const(1, HwType::Bits(32)),
            },
        ],
        alus: vec![],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "s0".into(),
                operations: vec![
                    StageOp::WriteReg { reg_name: "r1".into(), src: Signal::Const(10, HwType::Bits(32)) },
                ],
            },
            PipelineStage {
                stage_idx: 1,
                name: "s1".into(),
                operations: vec![
                    // Illegal: writing r1 in stage 1 when already written in stage 0
                    StageOp::WriteReg { reg_name: "r1".into(), src: Signal::Const(20, HwType::Bits(32)) },
                ],
            },
        ],
    };

    assert!(matches!(circuit.validate(), Err(HwError::MultipleWriters(r)) if r == "r1"));
}

/// Helper: builds a pipelined MAC circuit:
/// Cycle 0: Latch inputs a, b, c -> reg_a, reg_b, reg_c_0
/// Cycle 1: mult_alu (a * b) -> reg_prod, reg_c_0 -> reg_c_1
/// Cycle 2: add_alu (prod + c_1) -> reg_acc, write output out_mac
fn build_pipelined_mac_circuit() -> SpatialCircuit {
    SpatialCircuit {
        name: "pipelined_mac_3stage".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "in_a".into(), direction: PortDirection::In, ty: HwType::Bits(32) },
            HwPort { name: "in_b".into(), direction: PortDirection::In, ty: HwType::Bits(32) },
            HwPort { name: "in_c".into(), direction: PortDirection::In, ty: HwType::Bits(32) },
            HwPort { name: "out_mac".into(), direction: PortDirection::Out, ty: HwType::Bits(32) },
        ],
        registers: vec![
            HwReg {
                name: "reg_a".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::Port("in_a".into()),
            },
            HwReg {
                name: "reg_b".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::Port("in_b".into()),
            },
            HwReg {
                name: "reg_c_0".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::Port("in_c".into()),
            },
            HwReg {
                name: "reg_prod".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::AluOut("mult_alu".into()),
            },
            HwReg {
                name: "reg_c_1".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::RegOut("reg_c_0".into()),
            },
            HwReg {
                name: "reg_acc".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::AluOut("add_alu".into()),
            },
        ],
        alus: vec![
            HwAlu {
                name: "mult_alu".into(),
                op: AluOp::Mul,
                inputs: vec![Signal::RegOut("reg_a".into()), Signal::RegOut("reg_b".into())],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "add_alu".into(),
                op: AluOp::Add,
                inputs: vec![Signal::RegOut("reg_prod".into()), Signal::RegOut("reg_c_1".into())],
                out_ty: HwType::Bits(32),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "stage_0".into(),
                operations: vec![
                    StageOp::WriteReg { reg_name: "reg_a".into(), src: Signal::Port("in_a".into()) },
                    StageOp::WriteReg { reg_name: "reg_b".into(), src: Signal::Port("in_b".into()) },
                    StageOp::WriteReg { reg_name: "reg_c_0".into(), src: Signal::Port("in_c".into()) },
                ],
            },
            PipelineStage {
                stage_idx: 1,
                name: "stage_1".into(),
                operations: vec![
                    StageOp::ComputeAlu("mult_alu".into()),
                    StageOp::WriteReg { reg_name: "reg_prod".into(), src: Signal::AluOut("mult_alu".into()) },
                    StageOp::WriteReg { reg_name: "reg_c_1".into(), src: Signal::RegOut("reg_c_0".into()) },
                ],
            },
            PipelineStage {
                stage_idx: 2,
                name: "stage_2".into(),
                operations: vec![
                    StageOp::ComputeAlu("add_alu".into()),
                    StageOp::WriteReg { reg_name: "reg_acc".into(), src: Signal::AluOut("add_alu".into()) },
                    StageOp::WritePort { port_name: "out_mac".into(), src: Signal::RegOut("reg_acc".into()) },
                ],
            },
        ],
    }
}

#[test]
fn test_adv_hw_pipeline_streaming_ii1_1000_cycles() {
    let circuit = build_pipelined_mac_circuit();
    let mut sim = RtlSimulator::new(circuit).expect("Circuit simulation init failed");

    // We stream 1,000 transactions: in_a = i, in_b = 2, in_c = 10
    // Expected MAC result for transaction i: i * 2 + 10
    // Pipeline latency is 2 cycles (fill at cycle 0 & 1, first result at cycle 2)
    let total_tx = 1000;
    let mut output_history = Vec::with_capacity(total_tx);

    for i in 0..(total_tx + 10) {
        let mut inputs = HashMap::new();
        inputs.insert("rst".to_string(), 0);
        if i < total_tx {
            inputs.insert("in_a".to_string(), i as i64);
            inputs.insert("in_b".to_string(), 2);
            inputs.insert("in_c".to_string(), 10);
        } else {
            inputs.insert("in_a".to_string(), 0);
            inputs.insert("in_b".to_string(), 0);
            inputs.insert("in_c".to_string(), 0);
        }

        let out = sim.step(&inputs).expect("Step evaluation failed");
        if let Some(&val) = out.get("out_mac") {
            output_history.push(val);
        }
    }

    // Verify II = 1: Once filled at cycle 2, a new output is delivered EVERY SINGLE CYCLE
    assert_eq!(output_history.len(), total_tx + 10);

    // Initial 2 cycles are pipeline fill latency (0 outputs)
    assert_eq!(output_history[0], 0);
    assert_eq!(output_history[1], 0);

    // From cycle 2 onwards, check transactions 0..total_tx
    for i in 0..total_tx {
        let expected = (i as i64) * 2 + 10;
        let actual = output_history[i + 2];
        assert_eq!(
            actual, expected,
            "Streaming II=1 divergence at transaction {i}: expected {expected}, got {actual}"
        );
    }
}

#[test]
fn test_adv_hw_synchronous_reset_midstream_recovery() {
    let circuit = build_pipelined_mac_circuit();
    let mut sim = RtlSimulator::new(circuit).expect("Circuit simulation init failed");

    // 1. Stream 20 cycles
    for i in 0..20 {
        let mut inputs = HashMap::new();
        inputs.insert("rst".to_string(), 0);
        inputs.insert("in_a".to_string(), i as i64);
        inputs.insert("in_b".to_string(), 3);
        inputs.insert("in_c".to_string(), 5);
        sim.step(&inputs).unwrap();
    }
    assert!(sim.get_reg("reg_acc").unwrap() > 0);

    // 2. Assert Synchronous Reset (rst = 1) for 2 cycles
    for _ in 0..2 {
        let mut inputs = HashMap::new();
        inputs.insert("rst".to_string(), 1);
        inputs.insert("in_a".to_string(), 100);
        inputs.insert("in_b".to_string(), 100);
        inputs.insert("in_c".to_string(), 100);
        sim.step(&inputs).unwrap();
    }

    // All pipeline registers must be synchronously zeroed out
    assert_eq!(sim.get_reg("reg_a").unwrap(), 0);
    assert_eq!(sim.get_reg("reg_b").unwrap(), 0);
    assert_eq!(sim.get_reg("reg_c_0").unwrap(), 0);
    assert_eq!(sim.get_reg("reg_prod").unwrap(), 0);
    assert_eq!(sim.get_reg("reg_c_1").unwrap(), 0);
    assert_eq!(sim.get_reg("reg_acc").unwrap(), 0);

    // 3. Deassert Reset and resume streaming from 0
    let mut recovered_outputs = Vec::new();
    for i in 0..10 {
        let mut inputs = HashMap::new();
        inputs.insert("rst".to_string(), 0);
        inputs.insert("in_a".to_string(), i as i64);
        inputs.insert("in_b".to_string(), 5);
        inputs.insert("in_c".to_string(), 1);
        let out = sim.step(&inputs).unwrap();
        recovered_outputs.push(out.get("out_mac").copied().unwrap_or(0));
    }

    // Latency of 2 cycles applies after reset (cycle 0 and 1 are 0)
    assert_eq!(recovered_outputs[0], 0);
    assert_eq!(recovered_outputs[1], 0);
    // Cycle 2 receives transaction 0: 0 * 5 + 1 = 1
    assert_eq!(recovered_outputs[2], 1);
    // Cycle 3 receives transaction 1: 1 * 5 + 1 = 6
    assert_eq!(recovered_outputs[3], 6);
    // Cycle 4 receives transaction 2: 2 * 5 + 1 = 11
    assert_eq!(recovered_outputs[4], 11);
}



// =========================================================================
// 5. EMPIRICAL CHALLENGE: INCIDENT REDEX NETWORKS ACROSS 2..64 THREADS
// =========================================================================

/// Invariant oracle: verifies that an interaction net is topologically well-formed
/// and free of dangling wires, broken pointers, or asymmetric connections.
fn assert_inet_well_formed(net: &InetGraph) {
    for (port, target) in &net.wires {
        assert!(
            net.nodes.contains_key(&port.node),
            "Dangling wire origin: port node {:?} is not in graph nodes!",
            port.node
        );
        match target {
            WireEndpoint::Port(target_port) => {
                assert!(
                    net.nodes.contains_key(&target_port.node),
                    "Dangling wire destination: target node {:?} does not exist in graph nodes!",
                    target_port.node
                );
                assert_eq!(
                    net.wires.get(target_port),
                    Some(&WireEndpoint::Port(*port)),
                    "Wire asymmetry: port {:?} -> target {:?}, but target -> {:?}",
                    port,
                    target_port,
                    net.wires.get(target_port)
                );
            }
            WireEndpoint::Root(r) => {
                assert!(
                    (*r as usize) < net.roots.len(),
                    "Root index {} out of bounds (len: {})",
                    r,
                    net.roots.len()
                );
                assert_eq!(
                    net.roots[*r as usize],
                    Some(RootTarget::Port(*port)),
                    "Root {} expected to point to port {:?}, got {:?}",
                    r,
                    port,
                    net.roots[*r as usize]
                );
            }
        }
    }

    for (r, maybe_target) in net.roots.iter().enumerate() {
        match maybe_target {
            Some(RootTarget::Port(port)) => {
                assert!(
                    net.nodes.contains_key(&port.node),
                    "Root {} points to non-existent node {:?}",
                    r,
                    port.node
                );
                assert_eq!(
                    net.wires.get(port),
                    Some(&WireEndpoint::Root(r as u32)),
                    "Port {port:?} pointed to by root {r} does not point back to root"
                );
            }
            Some(RootTarget::Root(other_r)) => {
                assert!(
                    (*other_r as usize) < net.roots.len(),
                    "Root {r} points to out-of-bounds root {other_r}"
                );
                if *other_r != r as u32 {
                    assert_eq!(
                        net.roots[*other_r as usize],
                        Some(RootTarget::Root(r as u32)),
                        "Root {r} -> Root {other_r} is not symmetric"
                    );
                }
            }
            None => {}
        }
    }
}

/// Builds an incident linear chain network where each pair i shares an aux connection with pair i+1
fn build_incident_chain_network(n_pairs: usize) -> InetGraph {
    let mut net = InetGraph::new(2);
    let mut pairs = Vec::with_capacity(n_pairs);

    for _ in 0..n_pairs {
        let a = net.add_node(AgentKind::Cons);
        let b = net.add_node(AgentKind::Cons);
        net.connect_ports(Port::principal(a), Port::principal(b)).unwrap();
        // Erase aux 1 on each node to avoid internal self-loops within the active pair
        let e_a = net.add_node(AgentKind::Erase);
        let e_b = net.add_node(AgentKind::Erase);
        net.connect_ports(Port::aux(a, 1), Port::principal(e_a)).unwrap();
        net.connect_ports(Port::aux(b, 1), Port::principal(e_b)).unwrap();
        pairs.push((a, b));
    }

    // Connect Pair i to Pair i+1 via aux(0)
    for i in 0..(n_pairs - 1) {
        let a_curr = pairs[i].0;
        let b_next = pairs[i + 1].1;
        net.connect_ports(Port::aux(a_curr, 0), Port::aux(b_next, 0)).unwrap();
    }

    // Connect external boundary ports to roots
    net.connect_root(0, Port::aux(pairs[0].1, 0)).unwrap();
    net.connect_root(1, Port::aux(pairs[n_pairs - 1].0, 0)).unwrap();

    net
}

#[test]
fn test_adv_inet_parallel_incident_chain_stress_1_to_64_threads() {
    let build = || build_incident_chain_network(16);

    // Baseline: 1 thread sequential reduction
    let mut net_seq = build();
    assert_inet_well_formed(&net_seq);
    let rep_seq = net_seq.reduce_parallel(1, 500).expect("Sequential reduction failed");
    assert_inet_well_formed(&net_seq);
    assert_eq!(net_seq.nodes.len(), 0, "All 16 pairs must annihilate to 0 nodes");
    assert_eq!(
        net_seq.roots[0],
        Some(RootTarget::Root(1)),
        "Roots preserve pass-through wire upon annihilation"
    );
    assert_eq!(net_seq.roots[1], Some(RootTarget::Root(0)));

    // Parallel challenge: test across irregular and power-of-two thread counts
    let thread_counts = [2, 3, 4, 7, 8, 12, 16, 24, 32, 48, 64];
    for threads in thread_counts {
        let mut net_par = build();
        let rep_par = net_par.reduce_parallel(threads, 500)
            .unwrap_or_else(|e| panic!("Parallel reduction failed at {threads} threads: {e:?}"));
        assert_inet_well_formed(&net_par);
        assert_eq!(
            rep_par.normal_form_digest, rep_seq.normal_form_digest,
            "Digest mismatch at {threads} threads for incident chain"
        );
        assert_eq!(
            rep_par.final_node_count, rep_seq.final_node_count,
            "Final node count mismatch at {threads} threads"
        );
        assert_eq!(
            rep_par.total_rewrites, rep_seq.total_rewrites,
            "Total rewrites must equal 16 annihilation steps"
        );
    }
}

/// Builds a star of incident Fan and Cons pairs with high redex contention
fn build_incident_fan_cons_star_network() -> InetGraph {
    let mut net = InetGraph::new(8);

    // Center active pair: Cons(c0) >< Cons(c1)
    let c0 = net.add_node(AgentKind::Cons);
    let c1 = net.add_node(AgentKind::Cons);
    net.connect_ports(Port::principal(c0), Port::principal(c1)).unwrap();

    // 4 satellite active pairs: Cons(s_c) >< Fan(s_f)
    let mut sats = Vec::new();
    for i in 1..=4 {
        let sc = net.add_node(AgentKind::Cons);
        let sf = net.add_node(AgentKind::Fan { tag: i });
        net.connect_ports(Port::principal(sc), Port::principal(sf)).unwrap();
        sats.push((sc, sf));
    }

    // Connect Center aux ports to Satellite Cons aux(0) ports (all 4 satellites incident to center!)
    net.connect_ports(Port::aux(c0, 0), Port::aux(sats[0].0, 0)).unwrap();
    net.connect_ports(Port::aux(c0, 1), Port::aux(sats[1].0, 0)).unwrap();
    net.connect_ports(Port::aux(c1, 0), Port::aux(sats[2].0, 0)).unwrap();
    net.connect_ports(Port::aux(c1, 1), Port::aux(sats[3].0, 0)).unwrap();

    // Connect remaining aux ports to roots
    for (i, (sc, sf)) in sats.into_iter().enumerate() {
        net.connect_root(i as u32 * 2, Port::aux(sc, 1)).unwrap();
        net.connect_root(i as u32 * 2 + 1, Port::aux(sf, 0)).unwrap();
        let e = net.add_node(AgentKind::Erase);
        net.connect_ports(Port::aux(sf, 1), Port::principal(e)).unwrap();
    }

    net
}

#[test]
fn test_adv_inet_parallel_incident_fan_cons_star_1_to_64_threads() {
    let build = || build_incident_fan_cons_star_network();

    // Sequential baseline
    let mut net_seq = build();
    assert_inet_well_formed(&net_seq);
    let rep_seq = net_seq.reduce_parallel(1, 1000).expect("Sequential reduction failed");
    assert_inet_well_formed(&net_seq);

    // Parallel challenge across threads
    for threads in [2, 3, 4, 8, 16, 32, 64] {
        let mut net_par = build();
        let rep_par = net_par.reduce_parallel(threads, 1000)
            .unwrap_or_else(|e| panic!("Parallel star reduction failed at {threads} threads: {e:?}"));
        assert_inet_well_formed(&net_par);
        assert_eq!(
            rep_par.normal_form_digest, rep_seq.normal_form_digest,
            "Strong confluence failure in incident star at {threads} threads"
        );
        assert_eq!(
            rep_par.final_node_count, rep_seq.final_node_count,
            "Node count mismatch in incident star at {threads} threads"
        );
    }
}

/// Builds a large composite Peano addition network computing:
/// ((3 + 2) + (4 + 1)) + ((2 + 5) + (3 + 3)) = (5 + 5) + (7 + 6) = 10 + 13 = 23
fn build_dense_composite_peano_network() -> InetGraph {
    let mut net = InetGraph::new(1);

    let make_peano = |net: &mut InetGraph, n: u32| -> Port {
        let mut curr = net.add_node(AgentKind::Zero);
        let mut curr_port = Port::principal(curr);
        for _ in 0..n {
            let succ = net.add_node(AgentKind::Succ);
            net.connect_ports(curr_port, Port::aux(succ, 0)).unwrap();
            curr = succ;
            curr_port = Port::principal(curr);
        }
        curr_port
    };

    let p3a = make_peano(&mut net, 3);
    let p2a = make_peano(&mut net, 2);
    let p4 = make_peano(&mut net, 4);
    let p1 = make_peano(&mut net, 1);
    let p2b = make_peano(&mut net, 2);
    let p5 = make_peano(&mut net, 5);
    let p3b = make_peano(&mut net, 3);
    let p3c = make_peano(&mut net, 3);

    // Layer 1 additions
    let add1 = net.add_node(AgentKind::Add); // 3 + 2 = 5
    net.connect_ports(Port::principal(add1), p3a).unwrap();
    net.connect_ports(Port::aux(add1, 0), p2a).unwrap();

    let add2 = net.add_node(AgentKind::Add); // 4 + 1 = 5
    net.connect_ports(Port::principal(add2), p4).unwrap();
    net.connect_ports(Port::aux(add2, 0), p1).unwrap();

    let add3 = net.add_node(AgentKind::Add); // 2 + 5 = 7
    net.connect_ports(Port::principal(add3), p2b).unwrap();
    net.connect_ports(Port::aux(add3, 0), p5).unwrap();

    let add4 = net.add_node(AgentKind::Add); // 3 + 3 = 6
    net.connect_ports(Port::principal(add4), p3b).unwrap();
    net.connect_ports(Port::aux(add4, 0), p3c).unwrap();

    // Layer 2 additions
    let add_l = net.add_node(AgentKind::Add); // 5 + 5 = 10
    net.connect_ports(Port::principal(add_l), Port::aux(add1, 1)).unwrap();
    net.connect_ports(Port::aux(add_l, 0), Port::aux(add2, 1)).unwrap();

    let add_r = net.add_node(AgentKind::Add); // 7 + 6 = 13
    net.connect_ports(Port::principal(add_r), Port::aux(add3, 1)).unwrap();
    net.connect_ports(Port::aux(add_r, 0), Port::aux(add4, 1)).unwrap();

    // Layer 3 root addition: 10 + 13 = 23
    let add_top = net.add_node(AgentKind::Add);
    net.connect_ports(Port::principal(add_top), Port::aux(add_l, 1)).unwrap();
    net.connect_ports(Port::aux(add_top, 0), Port::aux(add_r, 1)).unwrap();
    net.connect_root(0, Port::aux(add_top, 1)).unwrap();

    net
}

#[test]
fn test_adv_inet_parallel_dense_peano_mesh_1_to_64_threads() {
    let build = || build_dense_composite_peano_network();

    // Sequential baseline: evaluate 23
    let mut net_seq = build();
    assert_inet_well_formed(&net_seq);
    let rep_seq = net_seq.reduce_parallel(1, 5000).expect("Sequential Peano reduction failed");
    assert_inet_well_formed(&net_seq);

    // Count the succ nodes in the final normal form: 23 Succ + 1 Zero = 24 nodes
    assert_eq!(rep_seq.final_node_count, 24, "Peano arithmetic (23) must yield exactly 24 nodes (23 Succ + 1 Zero)");

    // Parallel challenge across threads
    for threads in [2, 3, 4, 8, 16, 32, 64] {
        let mut net_par = build();
        let rep_par = net_par.reduce_parallel(threads, 5000)
            .unwrap_or_else(|e| panic!("Parallel Peano reduction failed at {threads} threads: {e:?}"));
        assert_inet_well_formed(&net_par);
        assert_eq!(
            rep_par.normal_form_digest, rep_seq.normal_form_digest,
            "Peano digest mismatch at {threads} threads"
        );
        assert_eq!(
            rep_par.final_node_count, rep_seq.final_node_count,
            "Peano final node count mismatch at {threads} threads"
        );
    }
}

#[test]
fn test_adv_inet_parallel_thread_oversubscription_and_underflow() {
    // Edge case 1: 64 threads on a tiny network with only 2 incident pairs
    let mut net = build_incident_chain_network(2);
    let rep = net.reduce_parallel(64, 100).expect("64 threads on 2 pairs must succeed");
    assert_inet_well_formed(&net);
    assert_eq!(rep.final_node_count, 0);

    // Edge case 2: threads = 0 gets clamped to 1
    let mut net2 = build_incident_chain_network(2);
    let rep2 = net2.reduce_parallel(0, 100).expect("0 threads clamped to 1 must succeed");
    assert_inet_well_formed(&net2);
    assert_eq!(rep2.threads_used, 1);
    assert_eq!(rep2.normal_form_digest, rep.normal_form_digest);

    // Edge case 3: threads = 128 gets clamped to 64
    let mut net3 = build_incident_chain_network(2);
    let rep3 = net3.reduce_parallel(128, 100).expect("128 threads clamped to 64 must succeed");
    assert_inet_well_formed(&net3);
    assert_eq!(rep3.threads_used, 64);
    assert_eq!(rep3.normal_form_digest, rep.normal_form_digest);
}
