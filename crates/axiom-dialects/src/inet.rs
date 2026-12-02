#![forbid(unsafe_code)]

//! Milestone P3-W1A: Lafont Interaction Net Dialect (`inet.parallel`)
//! Implements FEAT-P3-14 (node-port graph, active pair rewrites, lock-free parallel wave reduction,
//! and Strong Confluence verification via BLAKE3 canonical normal form digest).

use blake3::Hasher;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet, VecDeque};

/// Unique identifier for an agent node in the interaction net.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct NodeId(pub u32);

/// Port designation within an agent.
/// Slot 0 is ALWAYS the Unique Principal Port.
/// Slots 1..N are Auxiliary Ports (Aux0 = slot 1, Aux1 = slot 2, ...).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Port {
    pub node: NodeId,
    pub slot: u8,
}

impl Port {
    pub const PRINCIPAL: u8 = 0;

    #[inline]
    pub fn is_principal(&self) -> bool {
        self.slot == Self::PRINCIPAL
    }

    #[inline]
    pub fn principal(node: NodeId) -> Self {
        Self {
            node,
            slot: Self::PRINCIPAL,
        }
    }

    #[inline]
    pub fn aux(node: NodeId, aux_idx: u8) -> Self {
        Self {
            node,
            slot: aux_idx + 1,
        }
    }
}

/// Destination endpoint of a wire.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum WireEndpoint {
    Port(Port),
    Root(u32), // External boundary interface port
}

/// Target attached to an external boundary root port (`Root(r)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RootTarget {
    Port(Port),
    Root(u32),
}

/// Agent kinds adhering to Lafont interaction net combinators and Peano arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AgentKind {
    /// Constructor node: Arity 2 (Principal, Aux0, Aux1). Tag = 1.
    Cons,
    /// Duplicator / Fan node: Arity 2 (Principal, Aux0, Aux1) with integer tag. Tag = 2.
    Fan { tag: u32 },
    /// Peano Addition node: Arity 2. Principal = X, Aux0 = Y, Aux1 = X + Y. Tag = 3.
    Add,
    /// Peano Successor node: Arity 1. Principal = Succ(N), Aux0 = N. Tag = 4.
    Succ,
    /// Peano Zero node: Arity 0. Principal = Zero. Tag = 5.
    Zero,
    /// Eraser / Garbage Collector node: Arity 0. Principal = Target. Tag = 6.
    Erase,
}

impl AgentKind {
    pub fn aux_arity(&self) -> u8 {
        match self {
            Self::Cons => 2,
            Self::Fan { .. } => 2,
            Self::Add => 2,
            Self::Succ => 1,
            Self::Zero => 0,
            Self::Erase => 0,
        }
    }

    pub fn total_ports(&self) -> u8 {
        1 + self.aux_arity()
    }

    pub fn numeric_tag(&self) -> u32 {
        match self {
            Self::Cons => 1,
            Self::Fan { .. } => 2,
            Self::Add => 3,
            Self::Succ => 4,
            Self::Zero => 5,
            Self::Erase => 6,
        }
    }
}

/// Internal node representation in the graph.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AgentNode {
    pub id: NodeId,
    pub kind: AgentKind,
}

/// An active pair (redex) formed by two agents meeting at their principal ports.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ActivePair {
    pub node_a: NodeId,
    pub node_b: NodeId,
}

impl ActivePair {
    pub fn new(a: NodeId, b: NodeId) -> Self {
        if a <= b {
            Self {
                node_a: a,
                node_b: b,
            }
        } else {
            Self {
                node_a: b,
                node_b: a,
            }
        }
    }
}

/// Errors occurring during graph construction, rewrites, or reduction.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InetError {
    #[error("Port {port:?} is already connected to {existing:?}")]
    PortAlreadyConnected {
        port: Port,
        existing: WireEndpoint,
    },

    #[error("Port slot {slot} exceeds arity {max_ports} for node {node:?}")]
    PortOutOfBounds {
        node: NodeId,
        slot: u8,
        max_ports: u8,
    },

    #[error("Node not found: {0:?}")]
    NodeNotFound(NodeId),

    #[error("Invalid active pair: nodes {0:?} and {1:?} are not connected at principal ports")]
    InvalidActivePair(NodeId, NodeId),

    #[error("Unsupported interaction rule between {0:?} and {1:?}")]
    UnsupportedActivePair(AgentKind, AgentKind),

    #[error("Maximum reduction steps exceeded: {0}")]
    MaxStepsExceeded(u64),

    #[error("Strong confluence violation: single-thread digest {single} != multi-thread digest {multi}")]
    ConfluenceViolation { single: String, multi: String },
}

/// Graph representation of an Interaction Net.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InetGraph {
    pub nodes: HashMap<NodeId, AgentNode>,
    pub wires: HashMap<Port, WireEndpoint>,
    pub roots: Vec<Option<RootTarget>>,
    pub next_node_id: u32,
}

impl InetGraph {
    pub fn new(num_roots: usize) -> Self {
        Self {
            nodes: HashMap::new(),
            wires: HashMap::new(),
            roots: vec![None; num_roots],
            next_node_id: 1,
        }
    }

    pub fn add_node(&mut self, kind: AgentKind) -> NodeId {
        let id = NodeId(self.next_node_id);
        self.next_node_id += 1;
        self.nodes.insert(id, AgentNode { id, kind });
        id
    }

    pub fn connect_ports(&mut self, p1: Port, p2: Port) -> Result<(), InetError> {
        self.validate_port(&p1)?;
        self.validate_port(&p2)?;

        self.wires.insert(p1, WireEndpoint::Port(p2));
        self.wires.insert(p2, WireEndpoint::Port(p1));
        Ok(())
    }

    pub fn connect_root(&mut self, root_idx: u32, port: Port) -> Result<(), InetError> {
        self.validate_port(&port)?;
        if (root_idx as usize) >= self.roots.len() {
            self.roots.resize(root_idx as usize + 1, None);
        }
        self.roots[root_idx as usize] = Some(RootTarget::Port(port));
        self.wires.insert(port, WireEndpoint::Root(root_idx));
        Ok(())
    }

    pub fn connect_roots(&mut self, r1: u32, r2: u32) {
        let max_idx = r1.max(r2) as usize;
        if max_idx >= self.roots.len() {
            self.roots.resize(max_idx + 1, None);
        }
        self.roots[r1 as usize] = Some(RootTarget::Root(r2));
        self.roots[r2 as usize] = Some(RootTarget::Root(r1));
    }

    pub fn get_target(&self, port: &Port) -> Option<WireEndpoint> {
        self.wires.get(port).copied()
    }

    fn validate_port(&self, port: &Port) -> Result<(), InetError> {
        let node = self
            .nodes
            .get(&port.node)
            .ok_or(InetError::NodeNotFound(port.node))?;
        let total = node.kind.total_ports();
        if port.slot >= total {
            return Err(InetError::PortOutOfBounds {
                node: port.node,
                slot: port.slot,
                max_ports: total,
            });
        }
        Ok(())
    }

    /// Finds all disjoint active pairs currently formed at principal ports.
    pub fn find_active_pairs(&self) -> Vec<ActivePair> {
        let mut pairs = Vec::new();
        let mut seen = HashSet::new();

        let mut sorted_node_ids: Vec<NodeId> = self.nodes.keys().copied().collect();
        sorted_node_ids.sort();

        for node_id in sorted_node_ids {
            if seen.contains(&node_id) {
                continue;
            }
            let p_port = Port::principal(node_id);
            if let Some(WireEndpoint::Port(target)) = self.wires.get(&p_port) {
                if target.is_principal() && target.node != node_id {
                    let pair = ActivePair::new(node_id, target.node);
                    if !seen.contains(&target.node) {
                        seen.insert(node_id);
                        seen.insert(target.node);
                        pairs.push(pair);
                    }
                }
            }
        }
        pairs.sort();
        pairs
    }
}

/// Pure local transformation generated by an active pair rewrite.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteDelta {
    pub removed_nodes: Vec<NodeId>,
    pub new_nodes: Vec<(NodeId, AgentKind)>,
    pub rewirings: Vec<(WireEndpoint, WireEndpoint)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum RedexSide {
    DeletedAux(Port),
    Surviving(WireEndpoint),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum HalfEdgeSide {
    Int,
    Ext,
}

impl HalfEdgeSide {
    #[inline]
    fn opposite(self) -> Self {
        match self {
            Self::Int => Self::Ext,
            Self::Ext => Self::Int,
        }
    }
}

impl InetGraph {
    /// Resolves boundary rewirings across deleted auxiliary ports by chasing transitive
    /// alternating `(internal <-> external)` chains so deleted `NodeId`s are never re-inserted
    /// as dangling endpoints and closed self-loops evaporate cleanly.
    fn resolve_boundary_rewirings(
        &self,
        removed_a: NodeId,
        removed_b: NodeId,
        deleted_aux_ports: &[Port],
        int_partner: &HashMap<Port, RedexSide>,
        mut rewirings: Vec<(WireEndpoint, WireEndpoint)>,
    ) -> Vec<(WireEndpoint, WireEndpoint)> {
        let ext_partner = |q: Port| -> Option<RedexSide> {
            match self.get_target(&q) {
                None => None,
                Some(WireEndpoint::Root(r)) => Some(RedexSide::Surviving(WireEndpoint::Root(r))),
                Some(WireEndpoint::Port(p)) => {
                    if p.node == removed_a || p.node == removed_b {
                        Some(RedexSide::DeletedAux(p))
                    } else {
                        Some(RedexSide::Surviving(WireEndpoint::Port(p)))
                    }
                }
            }
        };

        let side_target = |q: Port, side: HalfEdgeSide| -> Option<RedexSide> {
            match side {
                HalfEdgeSide::Int => int_partner.get(&q).copied(),
                HalfEdgeSide::Ext => ext_partner(q),
            }
        };

        let mut visited: HashSet<(Port, HalfEdgeSide)> =
            HashSet::with_capacity(deleted_aux_ports.len() * 2);

        for &start_q in deleted_aux_ports {
            for start_side in [HalfEdgeSide::Int, HalfEdgeSide::Ext] {
                if visited.contains(&(start_q, start_side)) {
                    continue;
                }
                let Some(RedexSide::Surviving(ep_start)) = side_target(start_q, start_side) else {
                    continue;
                };

                visited.insert((start_q, start_side));
                let mut curr_q = start_q;
                let mut exit_side = start_side.opposite();

                loop {
                    if !visited.insert((curr_q, exit_side)) {
                        break;
                    }
                    match side_target(curr_q, exit_side) {
                        None => break,
                        Some(RedexSide::Surviving(ep_end)) => {
                            rewirings.push((ep_start, ep_end));
                            break;
                        }
                        Some(RedexSide::DeletedAux(next_q)) => {
                            let entered_side = exit_side;
                            if !visited.insert((next_q, entered_side)) {
                                break;
                            }
                            curr_q = next_q;
                            exit_side = entered_side.opposite();
                        }
                    }
                }
            }
        }

        rewirings
    }

    /// Computes the pure rewrite delta for an active pair.
    pub fn compute_pair_rewrite(
        &self,
        pair: ActivePair,
        id_gen: &mut u32,
    ) -> Result<RewriteDelta, InetError> {
        let node_a = self
            .nodes
            .get(&pair.node_a)
            .ok_or(InetError::NodeNotFound(pair.node_a))?;
        let node_b = self
            .nodes
            .get(&pair.node_b)
            .ok_or(InetError::NodeNotFound(pair.node_b))?;

        let mut alloc_node = |_kind: AgentKind| -> NodeId {
            let id = NodeId(*id_gen);
            *id_gen += 1;
            id
        };

        match (node_a.kind, node_b.kind) {
            // 1. ANNIHILATION: Cons >< Cons
            (AgentKind::Cons, AgentKind::Cons) => {
                let a0 = Port::aux(pair.node_a, 0);
                let a1 = Port::aux(pair.node_a, 1);
                let b0 = Port::aux(pair.node_b, 0);
                let b1 = Port::aux(pair.node_b, 1);
                let mut int_partner = HashMap::with_capacity(4);
                int_partner.insert(a0, RedexSide::DeletedAux(b0));
                int_partner.insert(b0, RedexSide::DeletedAux(a0));
                int_partner.insert(a1, RedexSide::DeletedAux(b1));
                int_partner.insert(b1, RedexSide::DeletedAux(a1));

                let rewirings = self.resolve_boundary_rewirings(
                    pair.node_a,
                    pair.node_b,
                    &[a0, a1, b0, b1],
                    &int_partner,
                    Vec::new(),
                );
                Ok(RewriteDelta {
                    removed_nodes: vec![pair.node_a, pair.node_b],
                    new_nodes: vec![],
                    rewirings,
                })
            }

            // 2. ANNIHILATION: Fan(t1) >< Fan(t2) where t1 == t2
            (AgentKind::Fan { tag: t1 }, AgentKind::Fan { tag: t2 }) if t1 == t2 => {
                let a0 = Port::aux(pair.node_a, 0);
                let a1 = Port::aux(pair.node_a, 1);
                let b0 = Port::aux(pair.node_b, 0);
                let b1 = Port::aux(pair.node_b, 1);
                let mut int_partner = HashMap::with_capacity(4);
                int_partner.insert(a0, RedexSide::DeletedAux(b0));
                int_partner.insert(b0, RedexSide::DeletedAux(a0));
                int_partner.insert(a1, RedexSide::DeletedAux(b1));
                int_partner.insert(b1, RedexSide::DeletedAux(a1));

                let rewirings = self.resolve_boundary_rewirings(
                    pair.node_a,
                    pair.node_b,
                    &[a0, a1, b0, b1],
                    &int_partner,
                    Vec::new(),
                );
                Ok(RewriteDelta {
                    removed_nodes: vec![pair.node_a, pair.node_b],
                    new_nodes: vec![],
                    rewirings,
                })
            }

            // 3. COMMUTATION: Cons >< Fan (Optimal Sharing Duplication)
            (AgentKind::Cons, AgentKind::Fan { tag })
            | (AgentKind::Fan { tag }, AgentKind::Cons) => {
                let (cons_id, fan_id) = if matches!(node_a.kind, AgentKind::Cons) {
                    (pair.node_a, pair.node_b)
                } else {
                    (pair.node_b, pair.node_a)
                };

                let f1 = alloc_node(AgentKind::Fan { tag });
                let f2 = alloc_node(AgentKind::Fan { tag });
                let c1 = alloc_node(AgentKind::Cons);
                let c2 = alloc_node(AgentKind::Cons);

                let c_a0 = Port::aux(cons_id, 0);
                let c_a1 = Port::aux(cons_id, 1);
                let f_a0 = Port::aux(fan_id, 0);
                let f_a1 = Port::aux(fan_id, 1);

                let mut int_partner = HashMap::with_capacity(4);
                int_partner.insert(
                    c_a0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(f1))),
                );
                int_partner.insert(
                    c_a1,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(f2))),
                );
                int_partner.insert(
                    f_a0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(c1))),
                );
                int_partner.insert(
                    f_a1,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(c2))),
                );

                let internal_wires = vec![
                    (
                        WireEndpoint::Port(Port::aux(f1, 0)),
                        WireEndpoint::Port(Port::aux(c1, 0)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f1, 1)),
                        WireEndpoint::Port(Port::aux(c2, 0)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f2, 0)),
                        WireEndpoint::Port(Port::aux(c1, 1)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f2, 1)),
                        WireEndpoint::Port(Port::aux(c2, 1)),
                    ),
                ];

                let rewirings = self.resolve_boundary_rewirings(
                    cons_id,
                    fan_id,
                    &[c_a0, c_a1, f_a0, f_a1],
                    &int_partner,
                    internal_wires,
                );

                Ok(RewriteDelta {
                    removed_nodes: vec![cons_id, fan_id],
                    new_nodes: vec![
                        (f1, AgentKind::Fan { tag }),
                        (f2, AgentKind::Fan { tag }),
                        (c1, AgentKind::Cons),
                        (c2, AgentKind::Cons),
                    ],
                    rewirings,
                })
            }

            // 4. COMMUTATION: Fan(t1) >< Fan(t2) where t1 != t2
            (AgentKind::Fan { tag: t1 }, AgentKind::Fan { tag: t2 }) => {
                let f1_new = alloc_node(AgentKind::Fan { tag: t2 });
                let f2_new = alloc_node(AgentKind::Fan { tag: t2 });
                let g1_new = alloc_node(AgentKind::Fan { tag: t1 });
                let g2_new = alloc_node(AgentKind::Fan { tag: t1 });

                let a0 = Port::aux(pair.node_a, 0);
                let a1 = Port::aux(pair.node_a, 1);
                let b0 = Port::aux(pair.node_b, 0);
                let b1 = Port::aux(pair.node_b, 1);

                let mut int_partner = HashMap::with_capacity(4);
                int_partner.insert(
                    a0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(f1_new))),
                );
                int_partner.insert(
                    a1,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(f2_new))),
                );
                int_partner.insert(
                    b0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(g1_new))),
                );
                int_partner.insert(
                    b1,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(g2_new))),
                );

                let internal_wires = vec![
                    (
                        WireEndpoint::Port(Port::aux(f1_new, 0)),
                        WireEndpoint::Port(Port::aux(g1_new, 0)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f1_new, 1)),
                        WireEndpoint::Port(Port::aux(g2_new, 0)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f2_new, 0)),
                        WireEndpoint::Port(Port::aux(g1_new, 1)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f2_new, 1)),
                        WireEndpoint::Port(Port::aux(g2_new, 1)),
                    ),
                ];

                let rewirings = self.resolve_boundary_rewirings(
                    pair.node_a,
                    pair.node_b,
                    &[a0, a1, b0, b1],
                    &int_partner,
                    internal_wires,
                );

                Ok(RewriteDelta {
                    removed_nodes: vec![pair.node_a, pair.node_b],
                    new_nodes: vec![
                        (f1_new, AgentKind::Fan { tag: t2 }),
                        (f2_new, AgentKind::Fan { tag: t2 }),
                        (g1_new, AgentKind::Fan { tag: t1 }),
                        (g2_new, AgentKind::Fan { tag: t1 }),
                    ],
                    rewirings,
                })
            }

            // 5. PEANO ADDITION BASE: Add >< Zero (0 + y = y)
            (AgentKind::Add, AgentKind::Zero) | (AgentKind::Zero, AgentKind::Add) => {
                let add_id = if matches!(node_a.kind, AgentKind::Add) {
                    pair.node_a
                } else {
                    pair.node_b
                };
                let zero_id = if matches!(node_a.kind, AgentKind::Zero) {
                    pair.node_a
                } else {
                    pair.node_b
                };

                let a0 = Port::aux(add_id, 0);
                let a1 = Port::aux(add_id, 1);
                let mut int_partner = HashMap::with_capacity(2);
                int_partner.insert(a0, RedexSide::DeletedAux(a1));
                int_partner.insert(a1, RedexSide::DeletedAux(a0));

                let rewirings = self.resolve_boundary_rewirings(
                    add_id,
                    zero_id,
                    &[a0, a1],
                    &int_partner,
                    Vec::new(),
                );

                Ok(RewriteDelta {
                    removed_nodes: vec![add_id, zero_id],
                    new_nodes: vec![],
                    rewirings,
                })
            }

            // 6. PEANO ADDITION STEP: Add >< Succ ((x + 1) + y = (x + y) + 1)
            (AgentKind::Add, AgentKind::Succ) | (AgentKind::Succ, AgentKind::Add) => {
                let add_id = if matches!(node_a.kind, AgentKind::Add) {
                    pair.node_a
                } else {
                    pair.node_b
                };
                let succ_id = if matches!(node_a.kind, AgentKind::Succ) {
                    pair.node_a
                } else {
                    pair.node_b
                };

                let new_add = alloc_node(AgentKind::Add);
                let new_succ = alloc_node(AgentKind::Succ);

                let add_a0 = Port::aux(add_id, 0);
                let add_a1 = Port::aux(add_id, 1);
                let succ_a0 = Port::aux(succ_id, 0);

                let mut int_partner = HashMap::with_capacity(3);
                int_partner.insert(
                    succ_a0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(new_add))),
                );
                int_partner.insert(
                    add_a0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::aux(new_add, 0))),
                );
                int_partner.insert(
                    add_a1,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(new_succ))),
                );

                let internal_wires = vec![(
                    WireEndpoint::Port(Port::aux(new_add, 1)),
                    WireEndpoint::Port(Port::aux(new_succ, 0)),
                )];

                let rewirings = self.resolve_boundary_rewirings(
                    add_id,
                    succ_id,
                    &[succ_a0, add_a0, add_a1],
                    &int_partner,
                    internal_wires,
                );

                Ok(RewriteDelta {
                    removed_nodes: vec![add_id, succ_id],
                    new_nodes: vec![
                        (new_add, AgentKind::Add),
                        (new_succ, AgentKind::Succ),
                    ],
                    rewirings,
                })
            }

            // 7. ARITHMETIC SHARING: Add >< Fan
            (AgentKind::Add, AgentKind::Fan { tag })
            | (AgentKind::Fan { tag }, AgentKind::Add) => {
                let add_id = if matches!(node_a.kind, AgentKind::Add) {
                    pair.node_a
                } else {
                    pair.node_b
                };
                let fan_id = if matches!(node_a.kind, AgentKind::Fan { .. }) {
                    pair.node_a
                } else {
                    pair.node_b
                };

                let f1 = alloc_node(AgentKind::Fan { tag });
                let f2 = alloc_node(AgentKind::Fan { tag });
                let a1 = alloc_node(AgentKind::Add);
                let a2 = alloc_node(AgentKind::Add);

                let a_a0 = Port::aux(add_id, 0);
                let a_a1 = Port::aux(add_id, 1);
                let f_a0 = Port::aux(fan_id, 0);
                let f_a1 = Port::aux(fan_id, 1);

                let mut int_partner = HashMap::with_capacity(4);
                int_partner.insert(
                    a_a0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(f1))),
                );
                int_partner.insert(
                    a_a1,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(f2))),
                );
                int_partner.insert(
                    f_a0,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(a1))),
                );
                int_partner.insert(
                    f_a1,
                    RedexSide::Surviving(WireEndpoint::Port(Port::principal(a2))),
                );

                let internal_wires = vec![
                    (
                        WireEndpoint::Port(Port::aux(f1, 0)),
                        WireEndpoint::Port(Port::aux(a1, 0)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f1, 1)),
                        WireEndpoint::Port(Port::aux(a2, 0)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f2, 0)),
                        WireEndpoint::Port(Port::aux(a1, 1)),
                    ),
                    (
                        WireEndpoint::Port(Port::aux(f2, 1)),
                        WireEndpoint::Port(Port::aux(a2, 1)),
                    ),
                ];

                let rewirings = self.resolve_boundary_rewirings(
                    add_id,
                    fan_id,
                    &[a_a0, a_a1, f_a0, f_a1],
                    &int_partner,
                    internal_wires,
                );

                Ok(RewriteDelta {
                    removed_nodes: vec![add_id, fan_id],
                    new_nodes: vec![
                        (f1, AgentKind::Fan { tag }),
                        (f2, AgentKind::Fan { tag }),
                        (a1, AgentKind::Add),
                        (a2, AgentKind::Add),
                    ],
                    rewirings,
                })
            }

            // 8. ERASURE: Erase >< Any
            (AgentKind::Erase, other_kind) | (other_kind, AgentKind::Erase) => {
                let erase_id = if matches!(node_a.kind, AgentKind::Erase) {
                    pair.node_a
                } else {
                    pair.node_b
                };
                let other_id = if matches!(node_a.kind, AgentKind::Erase) {
                    pair.node_b
                } else {
                    pair.node_a
                };

                let arity = other_kind.aux_arity();
                let mut new_nodes = Vec::with_capacity(arity as usize);
                let mut aux_ports = Vec::with_capacity(arity as usize);
                let mut int_partner = HashMap::with_capacity(arity as usize);

                for i in 0..arity {
                    let q = Port::aux(other_id, i);
                    let new_erase = alloc_node(AgentKind::Erase);
                    new_nodes.push((new_erase, AgentKind::Erase));
                    aux_ports.push(q);
                    int_partner.insert(
                        q,
                        RedexSide::Surviving(WireEndpoint::Port(Port::principal(new_erase))),
                    );
                }

                let rewirings = self.resolve_boundary_rewirings(
                    erase_id,
                    other_id,
                    &aux_ports,
                    &int_partner,
                    Vec::new(),
                );

                Ok(RewriteDelta {
                    removed_nodes: vec![erase_id, other_id],
                    new_nodes,
                    rewirings,
                })
            }

            (k1, k2) => Err(InetError::UnsupportedActivePair(k1, k2)),
        }
    }
}

/// Telemetry summary returned upon reaching normal form.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReductionReport {
    pub total_rewrites: u64,
    pub total_waves: u64,
    pub threads_used: usize,
    pub final_node_count: usize,
    pub normal_form_digest: String,
}

impl InetGraph {
    /// Reduces the interaction net to normal form in parallel across 1..64 threads using std::thread::scope.
    pub fn reduce_parallel(
        &mut self,
        num_threads: usize,
        max_steps: u64,
    ) -> Result<ReductionReport, InetError> {
        let threads = num_threads.clamp(1, 64);
        let mut total_rewrites = 0u64;
        let mut total_waves = 0u64;

        loop {
            if total_rewrites >= max_steps {
                return Err(InetError::MaxStepsExceeded(max_steps));
            }

            let active_pairs = self.find_active_pairs();
            if active_pairs.is_empty() {
                break; // Reached Normal Form!
            }

            total_waves += 1;
            let pair_count = active_pairs.len();

            // Select an independent, non-conflicting subset of active pairs for this wave.
            // Two active pairs conflict if any auxiliary port of one pair connects to a node in the other pair.
            let wave_pairs = if pair_count <= 1 || threads == 1 {
                active_pairs
            } else {
                self.select_independent_active_pairs(&active_pairs)
            };

            let wave_count = wave_pairs.len();

            if threads == 1 || wave_count == 1 {
                // Sequential execution path
                for pair in wave_pairs {
                    let mut id_gen = self.next_node_id;
                    let delta = self.compute_pair_rewrite(pair, &mut id_gen)?;
                    self.next_node_id = id_gen;
                    self.apply_delta(delta);
                    total_rewrites += 1;
                }
            } else {
                // Parallel wave execution across scoped threads with ZERO mutexes
                let chunk_size = wave_count.div_ceil(threads);
                let chunks: Vec<&[ActivePair]> = wave_pairs.chunks(chunk_size).collect();
                let actual_threads = chunks.len();

                // Allocate disjoint node ID intervals (max 4 new nodes per rewrite)
                let max_nodes_per_chunk = (chunk_size as u32) * 4;
                let base_id = self.next_node_id;
                self.next_node_id += (actual_threads as u32) * max_nodes_per_chunk;

                let deltas: Result<Vec<Vec<RewriteDelta>>, InetError> =
                    std::thread::scope(|s| {
                        let mut handles = Vec::with_capacity(actual_threads);
                        for (idx, chunk) in chunks.into_iter().enumerate() {
                            let thread_start_id = base_id + (idx as u32) * max_nodes_per_chunk;
                            let net_ref = &*self;
                            handles.push(s.spawn(move || {
                                let mut local_deltas = Vec::with_capacity(chunk.len());
                                let mut id_gen = thread_start_id;
                                for &pair in chunk {
                                    let delta = net_ref.compute_pair_rewrite(pair, &mut id_gen)?;
                                    local_deltas.push(delta);
                                }
                                Ok(local_deltas)
                            }));
                        }
                        handles.into_iter().map(|h| h.join().unwrap()).collect()
                    });

                let wave_deltas = deltas?;
                for thread_deltas in wave_deltas {
                    for delta in thread_deltas {
                        self.apply_delta(delta);
                        total_rewrites += 1;
                    }
                }
            }
        }

        let digest = self.canonical_digest();
        Ok(ReductionReport {
            total_rewrites,
            total_waves,
            threads_used: threads,
            final_node_count: self.nodes.len(),
            normal_form_digest: format!("blake3:{digest}"),
        })
    }

    /// Greedily partitions active pairs to select a maximal independent set.
    /// Two active pairs P1=(a1, b1) and P2=(a2, b2) conflict if any auxiliary port
    /// of P1 connects to a node in P2 (or vice versa).
    fn select_independent_active_pairs(&self, active_pairs: &[ActivePair]) -> Vec<ActivePair> {
        let mut node_to_pair = HashMap::with_capacity(active_pairs.len() * 2);
        for (idx, pair) in active_pairs.iter().enumerate() {
            node_to_pair.insert(pair.node_a, idx);
            node_to_pair.insert(pair.node_b, idx);
        }

        let mut conflicts = vec![HashSet::new(); active_pairs.len()];
        for (idx, pair) in active_pairs.iter().enumerate() {
            let mut check_node = |node_id: NodeId, count: u8| {
                for slot in 0..count {
                    if let Some(WireEndpoint::Port(target)) =
                        self.wires.get(&Port::aux(node_id, slot))
                    {
                        if let Some(&other_idx) = node_to_pair.get(&target.node) {
                            if other_idx != idx {
                                conflicts[idx].insert(other_idx);
                                conflicts[other_idx].insert(idx);
                            }
                        }
                    }
                }
            };

            if let Some(node_a) = self.nodes.get(&pair.node_a) {
                check_node(pair.node_a, node_a.kind.aux_arity());
            }
            if let Some(node_b) = self.nodes.get(&pair.node_b) {
                check_node(pair.node_b, node_b.kind.aux_arity());
            }
        }

        let mut in_wave = vec![false; active_pairs.len()];
        let mut wave_pairs = Vec::with_capacity(active_pairs.len());

        for (idx, pair) in active_pairs.iter().enumerate() {
            let has_conflict = conflicts[idx].iter().any(|&other| in_wave[other]);
            if !has_conflict {
                in_wave[idx] = true;
                wave_pairs.push(*pair);
            }
        }

        wave_pairs
    }

    /// Applies a delta to the graph topology while preventing dangling wires and preserving root links.
    pub fn apply_delta(&mut self, delta: RewriteDelta) {
        // Remove old nodes and cleanly detach both ends of their wire connections
        for node_id in delta.removed_nodes {
            if let Some(node) = self.nodes.remove(&node_id) {
                for slot in 0..node.kind.total_ports() {
                    let removed_port = Port {
                        node: node_id,
                        slot,
                    };
                    if let Some(prev_target) = self.wires.remove(&removed_port) {
                        match prev_target {
                            WireEndpoint::Port(other_p) => {
                                if self.wires.get(&other_p) == Some(&WireEndpoint::Port(removed_port))
                                {
                                    self.wires.remove(&other_p);
                                }
                            }
                            WireEndpoint::Root(r) => {
                                if let Some(slot_ref) = self.roots.get_mut(r as usize) {
                                    if *slot_ref == Some(RootTarget::Port(removed_port)) {
                                        *slot_ref = None;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Insert new nodes
        for (new_id, kind) in delta.new_nodes {
            self.nodes.insert(new_id, AgentNode { id: new_id, kind });
        }

        // Resolve rewirings
        for (ep1, ep2) in delta.rewirings {
            self.connect_endpoints(ep1, ep2);
        }
    }

    fn connect_endpoints(&mut self, ep1: WireEndpoint, ep2: WireEndpoint) {
        match (ep1, ep2) {
            (WireEndpoint::Port(p1), WireEndpoint::Port(p2)) => {
                if self.nodes.contains_key(&p1.node) && self.nodes.contains_key(&p2.node) {
                    self.wires.insert(p1, WireEndpoint::Port(p2));
                    self.wires.insert(p2, WireEndpoint::Port(p1));
                }
            }
            (WireEndpoint::Port(p), WireEndpoint::Root(r))
            | (WireEndpoint::Root(r), WireEndpoint::Port(p)) => {
                if self.nodes.contains_key(&p.node) {
                    self.wires.insert(p, WireEndpoint::Root(r));
                    if (r as usize) >= self.roots.len() {
                        self.roots.resize(r as usize + 1, None);
                    }
                    self.roots[r as usize] = Some(RootTarget::Port(p));
                }
            }
            (WireEndpoint::Root(r1), WireEndpoint::Root(r2)) => {
                // Direct root-to-root pass-through wire (e.g. `0 + y -> y` between boundary roots)
                let max_idx = r1.max(r2) as usize;
                if max_idx >= self.roots.len() {
                    self.roots.resize(max_idx + 1, None);
                }
                self.roots[r1 as usize] = Some(RootTarget::Root(r2));
                self.roots[r2 as usize] = Some(RootTarget::Root(r1));
            }
        }
    }

    /// Computes a `NodeId`-independent canonical ordering and BLAKE3 digest for a single
    /// disconnected component by taking the lexicographically minimal BFS encoding across
    /// all minimal-tag starting nodes in the component.
    fn canonicalize_disconnected_component(&self, comp: &[NodeId]) -> ([u8; 32], Vec<NodeId>) {
        let node_tag_key = |id: NodeId| -> (u32, u32) {
            let kind = self.nodes[&id].kind;
            let fan_tag = match kind {
                AgentKind::Fan { tag } => tag,
                _ => 0,
            };
            (kind.numeric_tag(), fan_tag)
        };

        let min_key = comp.iter().copied().map(node_tag_key).min().unwrap_or((0, 0));
        let mut best: Option<([u8; 32], Vec<NodeId>)> = None;

        for &start in comp {
            if node_tag_key(start) != min_key {
                continue;
            }

            let mut local_map: HashMap<NodeId, u32> = HashMap::with_capacity(comp.len());
            let mut order: Vec<NodeId> = Vec::with_capacity(comp.len());
            let mut q: VecDeque<NodeId> = VecDeque::with_capacity(comp.len());

            local_map.insert(start, 0);
            order.push(start);
            q.push_back(start);

            while let Some(curr) = q.pop_front() {
                if let Some(node) = self.nodes.get(&curr) {
                    for slot in 0..node.kind.total_ports() {
                        let port = Port { node: curr, slot };
                        if let Some(WireEndpoint::Port(target)) = self.wires.get(&port) {
                            if let std::collections::hash_map::Entry::Vacant(e) =
                                local_map.entry(target.node)
                            {
                                let next_id = order.len() as u32;
                                e.insert(next_id);
                                order.push(target.node);
                                q.push_back(target.node);
                            }
                        }
                    }
                }
            }

            let mut sub_hasher = Hasher::new();
            sub_hasher.update(b"AXIOM-INET-DISCONNECTED-SUBGRAPH-v1\n");
            for (local_id, &orig_id) in order.iter().enumerate() {
                let node = &self.nodes[&orig_id];
                sub_hasher.update(&(local_id as u32).to_le_bytes());
                sub_hasher.update(&node.kind.numeric_tag().to_le_bytes());
                if let AgentKind::Fan { tag } = node.kind {
                    sub_hasher.update(&tag.to_le_bytes());
                }
                for slot in 0..node.kind.total_ports() {
                    let port = Port {
                        node: orig_id,
                        slot,
                    };
                    match self.wires.get(&port) {
                        Some(WireEndpoint::Port(target)) => {
                            sub_hasher.update(&[0x01]);
                            let t_id = local_map.get(&target.node).copied().unwrap_or(0);
                            sub_hasher.update(&t_id.to_le_bytes());
                            sub_hasher.update(&[target.slot]);
                        }
                        Some(WireEndpoint::Root(r)) => {
                            sub_hasher.update(&[0x02]);
                            sub_hasher.update(&r.to_le_bytes());
                        }
                        None => {
                            sub_hasher.update(&[0x00]);
                        }
                    }
                }
            }

            let digest = *sub_hasher.finalize().as_bytes();
            let replace = match &best {
                None => true,
                Some((best_digest, _)) => digest < *best_digest,
            };
            if replace {
                best = Some((digest, order));
            }
        }

        best.unwrap_or(([0u8; 32], Vec::new()))
    }

    /// Computes the alpha-normalized canonical BLAKE3 digest of the graph.
    /// Traverses from root ports in BFS order, and orders disconnected components by
    /// canonical subgraph BLAKE3 digest (`NodeId`-invariant across `1..64` worker chunks).
    pub fn canonical_digest(&self) -> String {
        let mut canonical_map: HashMap<NodeId, u32> = HashMap::with_capacity(self.nodes.len());
        let mut canon_order: Vec<NodeId> = Vec::with_capacity(self.nodes.len());
        let mut queue: VecDeque<NodeId> = VecDeque::new();

        // 1. Enqueue starting nodes connected to root ports in deterministic root order
        for rt in self.roots.iter().flatten() {
            if let RootTarget::Port(port) = rt {
                if let std::collections::hash_map::Entry::Vacant(e) = canonical_map.entry(port.node)
                {
                    let cid = canon_order.len() as u32;
                    e.insert(cid);
                    canon_order.push(port.node);
                    queue.push_back(port.node);
                }
            }
        }

        // 2. BFS traversal through ordered port connections
        while let Some(curr_node) = queue.pop_front() {
            if let Some(node) = self.nodes.get(&curr_node) {
                for slot in 0..node.kind.total_ports() {
                    let port = Port {
                        node: curr_node,
                        slot,
                    };
                    if let Some(WireEndpoint::Port(target)) = self.wires.get(&port) {
                        if let std::collections::hash_map::Entry::Vacant(e) =
                            canonical_map.entry(target.node)
                        {
                            let cid = canon_order.len() as u32;
                            e.insert(cid);
                            canon_order.push(target.node);
                            queue.push_back(target.node);
                        }
                    }
                }
            }
        }

        // 3. Partition disconnected nodes into connected components and sort by canonical subgraph BLAKE3 digest
        let mut seen_unrooted: HashSet<NodeId> = HashSet::new();
        let mut all_node_ids: Vec<NodeId> = self.nodes.keys().copied().collect();
        all_node_ids.sort();

        let mut disconnected_components: Vec<([u8; 32], Vec<NodeId>)> = Vec::new();
        for start_id in all_node_ids {
            if canonical_map.contains_key(&start_id) || !seen_unrooted.insert(start_id) {
                continue;
            }
            let mut comp = vec![start_id];
            let mut comp_q = VecDeque::from([start_id]);
            while let Some(curr) = comp_q.pop_front() {
                if let Some(node) = self.nodes.get(&curr) {
                    for slot in 0..node.kind.total_ports() {
                        let port = Port { node: curr, slot };
                        if let Some(WireEndpoint::Port(target)) = self.wires.get(&port) {
                            if !canonical_map.contains_key(&target.node)
                                && seen_unrooted.insert(target.node)
                            {
                                comp.push(target.node);
                                comp_q.push_back(target.node);
                            }
                        }
                    }
                }
            }
            disconnected_components.push(self.canonicalize_disconnected_component(&comp));
        }

        disconnected_components.sort_by_key(|a| a.0);
        for (_, ordered_comp_nodes) in disconnected_components {
            for orig_id in ordered_comp_nodes {
                let cid = canon_order.len() as u32;
                canonical_map.insert(orig_id, cid);
                canon_order.push(orig_id);
            }
        }

        // 4. Construct canonical byte buffer (including boundary root targets + canonical nodes)
        let mut hasher = Hasher::new();
        hasher.update(b"AXIOM-INET-NORMAL-FORM-v1\n");

        hasher.update(&(self.roots.len() as u32).to_le_bytes());
        for (r_idx, rt) in self.roots.iter().enumerate() {
            hasher.update(&(r_idx as u32).to_le_bytes());
            match rt {
                None => {
                    hasher.update(&[0x00]);
                }
                Some(RootTarget::Port(p)) => {
                    hasher.update(&[0x01]);
                    let target_canon = canonical_map.get(&p.node).copied().unwrap_or(0);
                    hasher.update(&target_canon.to_le_bytes());
                    hasher.update(&[p.slot]);
                }
                Some(RootTarget::Root(other_r)) => {
                    hasher.update(&[0x02]);
                    hasher.update(&other_r.to_le_bytes());
                }
            }
        }

        for (canon_id, orig_id) in canon_order.iter().enumerate() {
            let node = &self.nodes[orig_id];
            hasher.update(&(canon_id as u32).to_le_bytes());
            hasher.update(&node.kind.numeric_tag().to_le_bytes());
            if let AgentKind::Fan { tag } = node.kind {
                hasher.update(&tag.to_le_bytes());
            }

            for slot in 0..node.kind.total_ports() {
                let port = Port {
                    node: *orig_id,
                    slot,
                };
                match self.wires.get(&port) {
                    Some(WireEndpoint::Port(target)) => {
                        hasher.update(&[0x01]);
                        let target_canon = canonical_map.get(&target.node).copied().unwrap_or(0);
                        hasher.update(&target_canon.to_le_bytes());
                        hasher.update(&[target.slot]);
                    }
                    Some(WireEndpoint::Root(r)) => {
                        hasher.update(&[0x02]);
                        hasher.update(&r.to_le_bytes());
                    }
                    None => {
                        hasher.update(&[0x00]);
                    }
                }
            }
        }

        hasher.finalize().to_hex().to_string()
    }
}
