//! Graph-theory research loop: PROMETHEUS, ERIS and ARCHIMEDES for finite
//! multigraphs given as edge lists (`Athanor/Graph/EdgeList.lean`).
//!
//! * Every invariant has a Rust evaluator **and** a Lean term over the same
//!   definitions; the Lean side is the authority.
//! * Candidates are relations that hold on a small *training* window.
//! * Falsification uses a strictly larger *validation* window (exhaustive; it
//!   contains the training window) and then seeded random sampling of graphs
//!   beyond it. A witness only refutes a
//!   conjecture once the kernel accepts the certificate.
//! * Proof strategies are generic: `omega`, optionally with audited library
//!   facts instantiated as hypotheses. Facts come from the knowledge graph,
//!   not from this file.

use crate::json::Json;
use crate::lean::ProofRequest;
use crate::model::Domain;
use crate::research::{Candidate, Falsification};

/// An edge list, as in Lean: ordered pairs, loops allowed, repeats allowed.
pub type Graph = Vec<(u32, u32)>;

pub fn degree(g: &Graph, v: u32) -> u64 {
    g.iter()
        .map(|&(a, b)| (a == v) as u64 + (b == v) as u64)
        .sum()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Invariant {
    Vertices,
    Edges,
    DegreeSum,
    OddCount,
    Loops,
}

impl Invariant {
    pub const ALL: [Invariant; 5] = [
        Invariant::Vertices,
        Invariant::Edges,
        Invariant::DegreeSum,
        Invariant::OddCount,
        Invariant::Loops,
    ];

    pub fn eval(self, g: &Graph, n: u32) -> u64 {
        match self {
            Invariant::Vertices => n as u64,
            Invariant::Edges => g.len() as u64,
            Invariant::DegreeSum => (0..n).map(|v| degree(g, v)).sum(),
            Invariant::OddCount => (0..n).filter(|&v| degree(g, v) % 2 == 1).count() as u64,
            Invariant::Loops => g.iter().filter(|&&(a, b)| a == b).count() as u64,
        }
    }

    /// Lean term, in the context `(g : EdgeList) (n : Nat)`.
    pub fn lean(self) -> &'static str {
        match self {
            Invariant::Vertices => "n",
            Invariant::Edges => "g.length",
            Invariant::DegreeSum => "Athanor.Graph.degreeSum g n",
            Invariant::OddCount => "Athanor.Graph.oddCount g n",
            Invariant::Loops => "Athanor.Graph.loopCount g",
        }
    }

    pub fn tag(self) -> &'static str {
        match self {
            Invariant::Vertices => "vertices",
            Invariant::Edges => "edges",
            Invariant::DegreeSum => "degree-sum",
            Invariant::OddCount => "odd-count",
            Invariant::Loops => "loops",
        }
    }

    pub fn english(self) -> &'static str {
        match self {
            Invariant::Vertices => "the number of vertices",
            Invariant::Edges => "the number of edges",
            Invariant::DegreeSum => "the degree sum",
            Invariant::OddCount => "the number of odd-degree vertices",
            Invariant::Loops => "the number of loops",
        }
    }
}

/// Relation templates, ordered from strongest to weakest per pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Even(Invariant),
    Double(Invariant, Invariant),
    Le(Invariant, Invariant),
    LeDouble(Invariant, Invariant),
}

impl Relation {
    pub fn holds(self, g: &Graph, n: u32) -> bool {
        match self {
            Relation::Even(x) => x.eval(g, n) % 2 == 0,
            Relation::Double(x, y) => x.eval(g, n) == 2 * y.eval(g, n),
            Relation::Le(x, y) => x.eval(g, n) <= y.eval(g, n),
            Relation::LeDouble(x, y) => x.eval(g, n) <= 2 * y.eval(g, n),
        }
    }

    pub fn lean_body(self) -> String {
        match self {
            Relation::Even(x) => format!("{} % 2 = 0", x.lean()),
            Relation::Double(x, y) => format!("{} = 2 * {}", x.lean(), y.lean()),
            Relation::Le(x, y) => format!("{} ≤ {}", x.lean(), y.lean()),
            Relation::LeDouble(x, y) => format!("{} ≤ 2 * {}", x.lean(), y.lean()),
        }
    }

    pub fn lean_statement(self) -> String {
        format!(
            "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.WellFormed g n → {}",
            self.lean_body()
        )
    }

    pub fn id(self) -> String {
        match self {
            Relation::Even(x) => format!("conj:graph-{}-even", x.tag()),
            Relation::Double(x, y) => format!("conj:graph-{}-eq-2x-{}", x.tag(), y.tag()),
            Relation::Le(x, y) => format!("conj:graph-{}-le-{}", x.tag(), y.tag()),
            Relation::LeDouble(x, y) => format!("conj:graph-{}-le-2x-{}", x.tag(), y.tag()),
        }
    }

    pub fn english(self) -> String {
        match self {
            Relation::Even(x) => format!("In every finite multigraph, {} is even.", x.english()),
            Relation::Double(x, y) => format!(
                "In every finite multigraph, {} equals twice {}.",
                x.english(),
                y.english()
            ),
            Relation::Le(x, y) => format!(
                "In every finite multigraph, {} is at most {}.",
                x.english(),
                y.english()
            ),
            Relation::LeDouble(x, y) => format!(
                "In every finite multigraph, {} is at most twice {}.",
                x.english(),
                y.english()
            ),
        }
    }
}

/// A finite window of well-formed edge lists: `1 ≤ n ≤ max_vertices`,
/// `0 ≤ |g| ≤ max_edges`, every ordered endpoint pair, in increasing
/// `(n, |g|)` order so the first failure found is minimal in that order.
#[derive(Clone, Copy, Debug)]
pub struct Window {
    pub max_vertices: u32,
    pub max_edges: u32,
}

impl Window {
    pub const TRAINING: Window = Window {
        max_vertices: 2,
        max_edges: 2,
    };
    pub const VALIDATION: Window = Window {
        max_vertices: 4,
        max_edges: 4,
    };

    pub fn to_json(self) -> Json {
        Json::obj()
            .with("max_vertices", Json::int(self.max_vertices as i128))
            .with("max_edges", Json::int(self.max_edges as i128))
    }

    /// Visit every graph in the window; stop early when `f` returns false.
    pub fn for_each(self, mut f: impl FnMut(&Graph, u32) -> bool) -> u64 {
        let mut visited = 0;
        // The empty graph on zero vertices is part of the Lean statement too.
        visited += 1;
        if !f(&Vec::new(), 0) {
            return visited;
        }
        for n in 1..=self.max_vertices {
            let pairs: Vec<(u32, u32)> = (0..n).flat_map(|a| (0..n).map(move |b| (a, b))).collect();
            for len in 0..=self.max_edges {
                let mut idx = vec![0usize; len as usize];
                'tuples: loop {
                    let g: Graph = idx.iter().map(|&i| pairs[i]).collect();
                    visited += 1;
                    if !f(&g, n) {
                        return visited;
                    }
                    // Odometer increment over `pairs^len`.
                    let mut k = idx.len();
                    loop {
                        if k == 0 {
                            break 'tuples;
                        }
                        k -= 1;
                        idx[k] += 1;
                        if idx[k] < pairs.len() {
                            break;
                        }
                        idx[k] = 0;
                    }
                }
            }
        }
        visited
    }
}

#[derive(Clone, Debug)]
pub struct GraphConjecture {
    pub relation: Relation,
    pub training: Window,
    pub training_instances: u64,
}

impl GraphConjecture {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("id", Json::str(self.relation.id()))
            .with("statement", Json::str(self.relation.english()))
            .with("lean_statement", Json::str(self.relation.lean_statement()))
            .with("training_window", self.training.to_json())
            .with(
                "training_instances",
                Json::int(self.training_instances as i128),
            )
    }
}

/// PROMETHEUS for graphs: all relation templates over distinct invariant
/// pairs that hold throughout the training window. For each ordered pair only
/// the strongest surviving template is kept (`=2·` ≻ `≤` ≻ `≤2·`), so weaker
/// consequences of a surviving candidate are not proposed separately.
pub fn generate(training: Window) -> Vec<GraphConjecture> {
    let mut templates: Vec<Vec<Relation>> = Vec::new();
    for x in Invariant::ALL {
        templates.push(vec![Relation::Even(x)]);
    }
    for x in Invariant::ALL {
        for y in Invariant::ALL {
            if x != y {
                templates.push(vec![
                    Relation::Double(x, y),
                    Relation::Le(x, y),
                    Relation::LeDouble(x, y),
                ]);
            }
        }
    }
    let mut out = Vec::new();
    for family in templates {
        for relation in family {
            let mut ok = true;
            let examined = training.for_each(|g, n| {
                ok = relation.holds(g, n);
                ok
            });
            if ok {
                out.push(GraphConjecture {
                    relation,
                    training,
                    training_instances: examined,
                });
                break;
            }
        }
    }
    out
}

#[derive(Clone, Debug)]
pub struct GraphWitness {
    pub graph: Graph,
    pub vertices: u32,
    pub phase: &'static str,
    pub seed: Option<u64>,
}

impl GraphWitness {
    pub fn lean_graph(&self) -> String {
        let edges: Vec<String> = self
            .graph
            .iter()
            .map(|(a, b)| format!("({a}, {b})"))
            .collect();
        format!("[{}]", edges.join(", "))
    }

    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("edges", Json::str(self.lean_graph()))
            .with("vertices", Json::int(self.vertices as i128))
            .with("phase", Json::str(self.phase))
            .with(
                "seed",
                self.seed
                    .map(|s| Json::int(s as i128))
                    .unwrap_or(Json::Null),
            )
    }
}

#[derive(Clone, Debug)]
pub enum GraphSearch {
    Counterexample {
        witness: GraphWitness,
        examined: u64,
    },
    NoCounterexample {
        exhaustive: u64,
        random: u64,
        seed: u64,
    },
}

impl GraphSearch {
    pub fn to_json(&self, relation: Relation, window: Window) -> Json {
        match self {
            GraphSearch::Counterexample { witness, examined } => {
                let g = &witness.graph;
                let n = witness.vertices;
                let values = Invariant::ALL
                    .iter()
                    .map(|i| (i.tag().to_string(), Json::int(i.eval(g, n) as i128)))
                    .collect();
                Json::obj()
                    .with("outcome", Json::str("counterexample"))
                    .with("validation_window", window.to_json())
                    .with("examined", Json::int(*examined as i128))
                    .with("witness", witness.to_json())
                    .with("invariants", Json::Obj(values))
                    .with("failing_condition", Json::str(relation.lean_body()))
            }
            GraphSearch::NoCounterexample {
                exhaustive,
                random,
                seed,
            } => Json::obj()
                .with("outcome", Json::str("no_counterexample"))
                .with("validation_window", window.to_json())
                .with("exhaustive_instances", Json::int(*exhaustive as i128))
                .with("random_instances", Json::int(*random as i128))
                .with("seed", Json::int(*seed as i128))
                .with(
                    "note",
                    Json::str("bounded evidence only; not a proof of the universal statement"),
                ),
        }
    }
}

/// Deterministic 64-bit LCG (Knuth MMIX constants); reproducible from `seed`.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    fn below(&mut self, k: u64) -> u64 {
        self.next() % k
    }
}

/// ERIS for graphs: exhaustive validation window, then seeded sampling of
/// larger graphs (up to 8 vertices and 12 edges).
pub fn falsify(relation: Relation, window: Window, seed: u64, samples: u64) -> GraphSearch {
    let mut witness: Option<(Graph, u32)> = None;
    let examined = window.for_each(|g, n| {
        if relation.holds(g, n) {
            true
        } else {
            witness = Some((g.clone(), n));
            false
        }
    });
    if let Some((graph, vertices)) = witness {
        return GraphSearch::Counterexample {
            witness: GraphWitness {
                graph,
                vertices,
                phase: "exhaustive",
                seed: None,
            },
            examined,
        };
    }
    let mut rng = Lcg(seed);
    for i in 0..samples {
        let n = 1 + rng.below(8) as u32;
        let len = rng.below(13) as usize;
        let g: Graph = (0..len)
            .map(|_| (rng.below(n as u64) as u32, rng.below(n as u64) as u32))
            .collect();
        if !relation.holds(&g, n) {
            return GraphSearch::Counterexample {
                witness: GraphWitness {
                    graph: g,
                    vertices: n,
                    phase: "random",
                    seed: Some(seed),
                },
                examined: examined + i + 1,
            };
        }
    }
    GraphSearch::NoCounterexample {
        exhaustive: examined,
        random: samples,
        seed,
    }
}

/// Kernel certificate that the universal statement fails on the witness.
pub fn certificate(relation: Relation, witness: &GraphWitness, name: &str) -> ProofRequest {
    ProofRequest {
        theorem_name: name.to_string(),
        statement: format!("¬ ({})", relation.lean_statement()),
        script: format!(
            "intro h\n\
             have hw := h {g} {n} ((Athanor.Graph.wellFormedB_spec _ _).mp (by decide))\n\
             revert hw\n\
             decide",
            g = witness.lean_graph(),
            n = witness.vertices
        ),
    }
}

/// Unfolds every recursive graph definition used by the invariants.
const UNFOLD: &str = "Athanor.Graph.oddCount, Athanor.Graph.degreeSum, Athanor.Graph.loopCount, Athanor.Graph.ind, beq_iff_eq";

/// Generic induction on the number of vertices. Applies to any relation
/// between per-vertex sums: the hypothesis `hg` is dropped (the claim is then
/// stronger and does not depend on well-formedness), the recursive
/// definitions are unfolded one step, and each indicator case goes to `omega`.
pub fn induction_script() -> String {
    [
        "intro g n hg".to_string(),
        "clear hg".to_string(),
        "induction n with".to_string(),
        format!("| zero => simp [{UNFOLD}]"),
        "| succ n ih =>".to_string(),
        format!("  simp only [{UNFOLD}] at *"),
        "  split <;> omega".to_string(),
    ]
    .join("\n")
}

impl Candidate for GraphConjecture {
    fn id(&self) -> String {
        self.relation.id()
    }
    fn english(&self) -> String {
        self.relation.english()
    }
    fn lean_statement(&self) -> String {
        self.relation.lean_statement()
    }
    fn domain(&self) -> Domain {
        Domain::GraphTheory
    }
    fn generator(&self) -> &'static str {
        "graph_invariant_relations"
    }
    fn rationale(&self) -> String {
        format!(
            "strongest template for this invariant pair that holds on all {} graphs of the training window",
            self.training_instances
        )
    }
    fn to_json(&self) -> Json {
        GraphConjecture::to_json(self)
    }
    fn definitions(&self) -> Vec<(&'static str, &'static str)> {
        vec![
            ("def:graph-well-formed", "WellFormed"),
            ("def:graph-degree-sum", "degreeSum"),
            ("def:graph-odd-count", "oddCount"),
            ("def:graph-loop-count", "loopCount"),
        ]
    }
    fn falsify(&self, seed: u64) -> Falsification {
        let window = Window::VALIDATION;
        let search = falsify(self.relation, window, seed, 20_000);
        let json = search.to_json(self.relation, window);
        match search {
            GraphSearch::Counterexample { witness, .. } => Falsification::Witness {
                summary: format!(
                    "witness {} on {} vertices ({} phase)",
                    witness.lean_graph(),
                    witness.vertices,
                    witness.phase
                ),
                certificate: certificate(
                    self.relation,
                    &witness,
                    &format!("refute_{}", sanitize(&self.id())),
                ),
                json,
            },
            GraphSearch::NoCounterexample {
                exhaustive, random, ..
            } => Falsification::Survived {
                summary: format!("{exhaustive} exhaustive + {random} seeded random graphs"),
                json,
            },
        }
    }
    fn certificate_dependencies(&self) -> Vec<&'static str> {
        vec!["thm:well-formed-decidable"]
    }
    fn intro(&self) -> &'static str {
        "intro g n hg"
    }
    fn fact_prefix(&self) -> &'static str {
        "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.WellFormed g n →"
    }
    fn fact_args(&self) -> &'static str {
        "g n hg"
    }
    fn structural_strategies(&self) -> Vec<(String, String)> {
        vec![("graph_induction_vertices".to_string(), induction_script())]
    }
}

fn sanitize(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn graph_candidates_offer_the_vertex_induction() {
        let c = generate(Window::TRAINING).remove(0);
        let st = c.structural_strategies();
        assert_eq!(st[0].0, "graph_induction_vertices");
        assert!(st[0].1.contains("induction n with"));
        assert_eq!(c.intro(), "intro g n hg");
    }

    #[test]
    fn window_counts_match_the_closed_form() {
        // 1 (n = 0) + Σ_{n=1..2} Σ_{L=0..2} (n²)^L = 1 + (1+1+1) + (1+4+16).
        let mut count = 0;
        let visited = Window::TRAINING.for_each(|_, _| {
            count += 1;
            true
        });
        assert_eq!(visited, 25);
        assert_eq!(count, 25);
    }

    #[test]
    fn handshake_holds_and_a_false_bound_is_refuted() {
        let hs = Relation::Double(Invariant::DegreeSum, Invariant::Edges);
        assert!(matches!(
            falsify(hs, Window::VALIDATION, 7, 2_000),
            GraphSearch::NoCounterexample { .. }
        ));
        // "edges ≤ vertices" fails on one vertex with two loops.
        let bad = Relation::Le(Invariant::Edges, Invariant::Vertices);
        match falsify(bad, Window::VALIDATION, 7, 0) {
            GraphSearch::Counterexample { witness, .. } => {
                assert_eq!(witness.vertices, 1);
                assert_eq!(witness.graph, vec![(0, 0), (0, 0)]);
            }
            other => panic!("expected counterexample, got {other:?}"),
        }
    }

    #[test]
    fn generator_keeps_true_relations_and_only_the_strongest_per_pair() {
        let cands = generate(Window::TRAINING);
        let rels: Vec<Relation> = cands.iter().map(|c| c.relation).collect();
        assert!(rels.contains(&Relation::Double(Invariant::DegreeSum, Invariant::Edges)));
        assert!(rels.contains(&Relation::Even(Invariant::OddCount)));
        assert!(!rels.contains(&Relation::Le(Invariant::DegreeSum, Invariant::Edges)));
        for r in &rels {
            assert!(Window::TRAINING.for_each(|g, n| r.holds(g, n)) > 0);
        }
    }
}
