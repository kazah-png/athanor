//! The knowledge compiler: connects generation, falsification, proof search,
//! kernel verification, persistence and reporting.
//!
//! Invariants enforced here:
//! * a status is only advanced through legal transitions (validated by the
//!   store, whose table is cross-checked against Lean);
//! * a conjecture is marked `formally_verified` only with an accepted kernel
//!   report attached;
//! * a conjecture is marked `refuted` only when the counterexample certificate
//!   was accepted by the kernel;
//! * every other outcome stays explicitly `inconclusive` or
//!   `experimentally_supported`.

use crate::archimedes;
use crate::conjecture::{self, Conjecture};
use crate::daedalus;
use crate::eris::{Eris, SearchOutcome};
use crate::graphs;
use crate::hermes;
use crate::janus::{self, StrategyStat};
use crate::json::Json;
use crate::lean::{ProofRequest, Toolchain, Verifier};
use crate::model::{Domain, Edge, Kind, Node, Relation, Status};
use crate::store::{now_utc, Store, StoreError};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

const CLASSICAL: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
const GRAPH_FILE: &str = "Athanor/Graph/EdgeList.lean";

/// A theorem of the trusted Lean library, as registered in the graph.
struct LibraryTheorem {
    /// Arguments instantiating the theorem in the context `g n hg`, when it
    /// may be offered to graph proof search as a hypothesis.
    fact_args: Option<&'static str>,
    id: &'static str,
    title: &'static str,
    statement: &'static str,
    lean: &'static str,
    axioms: &'static [&'static str],
    proof_name: &'static str,
    uses: &'static [&'static str],
}

/// Seed the edge-list graph theory of `Athanor/Graph/EdgeList.lean`.
///
/// The statements and axiom sets recorded here are claims about the trusted
/// library; `audit_foundations` re-checks every one of them with the kernel.
fn seed_graph_theory(store: &mut Store) -> Result<(), StoreError> {
    let defs: [(&str, &str, &str, &str); 5] = [
        (
            "def:graph-odd-count",
            "Number of odd-degree vertices",
            "Count of v < n whose degree is odd.",
            "Athanor.Graph.oddCount : Athanor.Graph.EdgeList → Nat → Nat",
        ),
        (
            "def:graph-loop-count",
            "Number of loops",
            "Count of edges (v, v).",
            "Athanor.Graph.loopCount : Athanor.Graph.EdgeList → Nat",
        ),
        (
            "def:graph-degree",
            "Vertex degree in an edge list",
            "Number of edge endpoints equal to v; a loop counts twice.",
            "Athanor.Graph.degree : Athanor.Graph.EdgeList → Nat → Nat",
        ),
        (
            "def:graph-degree-sum",
            "Degree sum over vertices 0..n-1",
            "Σ_{v<n} deg(v).",
            "Athanor.Graph.degreeSum : Athanor.Graph.EdgeList → Nat → Nat",
        ),
        (
            "def:graph-well-formed",
            "Well-formed edge list",
            "Every endpoint is a vertex index below n.",
            "Athanor.Graph.WellFormed : Athanor.Graph.EdgeList → Nat → Prop",
        ),
    ];
    for (id, title, statement, lean) in defs {
        ensure(
            store,
            Node::new(
                id,
                Kind::Definition,
                title,
                statement,
                GRAPH_FILE,
                &now_utc(),
            )
            .with_domain(Domain::GraphTheory)
            .with_lean(lean)
            .with_status(Status::Formalized),
            "graph theory definition",
        )?;
    }
    let theorems = [
        LibraryTheorem {
            fact_args: Some("g n hg"),
            id: "thm:handshake",
            title: "Handshake lemma (edge lists)",
            statement: "In a well-formed multigraph on n vertices the degree sum is twice the number of edges.",
            lean: "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.WellFormed g n → Athanor.Graph.degreeSum g n = 2 * g.length",
            axioms: CLASSICAL,
            proof_name: "Athanor.Graph.handshake",
            uses: &["def:graph-degree-sum", "def:graph-well-formed"],
        },
        LibraryTheorem {
            fact_args: None,
            id: "thm:degree-sum-even",
            title: "The degree sum is even",
            statement: "Corollary of the handshake lemma.",
            lean: "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.WellFormed g n → Athanor.Graph.degreeSum g n % 2 = 0",
            axioms: CLASSICAL,
            proof_name: "Athanor.Graph.degreeSum_even",
            uses: &["def:graph-degree-sum", "def:graph-well-formed"],
        },
        LibraryTheorem {
            fact_args: None,
            id: "thm:well-formed-decidable",
            title: "Executable well-formedness check is correct",
            statement: "wellFormedB g n = true ↔ WellFormed g n.",
            lean: "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.wellFormedB g n = true ↔ Athanor.Graph.WellFormed g n",
            axioms: &["propext", "Quot.sound"],
            proof_name: "Athanor.Graph.wellFormedB_spec",
            uses: &["def:graph-well-formed"],
        },
        LibraryTheorem {
            fact_args: Some("g n"),
            id: "thm:odd-count-parity",
            title: "Odd-degree count has the parity of the degree sum",
            statement: "Hand-written library lemma: oddCount g n ≡ degreeSum g n (mod 2).",
            lean: "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.oddCount g n % 2 = Athanor.Graph.degreeSum g n % 2",
            axioms: CLASSICAL,
            proof_name: "Athanor.Graph.oddCount_parity",
            uses: &["def:graph-degree-sum", "def:graph-odd-count"],
        },
        LibraryTheorem {
            fact_args: Some("g"),
            id: "thm:loops-le-length",
            title: "Loops are edges",
            statement: "Hand-written library lemma: loopCount g ≤ g.length.",
            lean: "∀ (g : Athanor.Graph.EdgeList), Athanor.Graph.loopCount g ≤ g.length",
            axioms: &["propext", "Quot.sound"],
            proof_name: "Athanor.Graph.loopCount_le_length",
            uses: &["def:graph-loop-count"],
        },
    ];
    for LibraryTheorem {
        fact_args,
        id,
        title,
        statement,
        lean,
        axioms,
        proof_name,
        uses,
    } in theorems
    {
        ensure(
            store,
            Node::new(id, Kind::Theorem, title, statement, GRAPH_FILE, &now_utc())
                .with_domain(Domain::GraphTheory)
                .with_lean(lean)
                .with_status(Status::FormallyVerified)
                .with_meta("axioms", Json::arr(axioms.iter().map(|a| Json::str(*a))))
                .with_meta("proof_name", Json::str(proof_name))
                .with_meta("trusted_file", Json::bool(true))
                .with_meta(
                    "graph_fact_args",
                    fact_args.map(Json::str).unwrap_or(Json::Null),
                ),
            "kernel-verified graph theory",
        )?;
        if let Some(node) = store.node_mut(id) {
            if !node.artifacts.iter().any(|a| a == GRAPH_FILE) {
                node.artifacts.push(GRAPH_FILE.into());
            }
        }
        for def in uses.iter().copied() {
            store.add_edge(Edge::new(id, def, Relation::UsesDefinition))?;
        }
    }
    store.add_edge(Edge::new(
        "thm:degree-sum-even",
        "thm:handshake",
        Relation::DependsOn,
    ))?;
    store.add_edge(Edge::new(
        "thm:handshake",
        "ax:classical-choice",
        Relation::DependsOn,
    ))?;
    Ok(())
}

/// Kernel audit of every seeded trusted-library theorem.
///
/// Returns one entry per node carrying a `proof_name`, in id order.
pub fn audit_foundations(
    store: &Store,
    verifier: &Verifier,
) -> Result<Vec<(String, crate::lean::FoundationAudit)>, String> {
    let mut out = Vec::new();
    let mut nodes: Vec<&Node> = store
        .graph()
        .nodes
        .iter()
        .filter(|n| n.metadata.get("trusted_file").and_then(|v| v.as_bool()) == Some(true))
        .collect();
    nodes.sort_by(|a, b| a.id.cmp(&b.id));
    for node in nodes {
        let Some(proof) = node.metadata.get("proof_name").and_then(|v| v.as_str()) else {
            continue;
        };
        let Some(statement) = node.lean_statement.as_deref() else {
            continue;
        };
        let axioms: Vec<String> = node
            .metadata
            .get("axioms")
            .and_then(|v| v.as_arr())
            .map(|a| {
                a.iter()
                    .filter_map(|x| x.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default();
        let audit = verifier
            .audit_foundation(proof, statement, &axioms)
            .map_err(|e| e.to_string())?;
        out.push((node.id.clone(), audit));
    }
    Ok(out)
}

pub struct PipelineConfig {
    pub store_dir: PathBuf,
    pub artifact_dir: PathBuf,
    pub lean_root: Option<PathBuf>,
    /// JANUS statistics used to order the proof portfolio empirically.
    pub strategy_stats_path: PathBuf,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Verified,
    Refuted,
    Inconclusive,
    Unformalized,
    Skipped,
}

impl Outcome {
    pub fn tag(self) -> &'static str {
        match self {
            Outcome::Verified => "verified",
            Outcome::Refuted => "refuted",
            Outcome::Inconclusive => "inconclusive",
            Outcome::Unformalized => "unformalized",
            Outcome::Skipped => "skipped",
        }
    }
}

pub struct ConjectureResult {
    pub id: String,
    pub outcome: Outcome,
    pub detail: String,
}

pub struct RunSummary {
    pub run_id: String,
    /// Number of trusted-library theorems re-checked by the kernel this run.
    pub foundations_audited: usize,
    pub results: Vec<ConjectureResult>,
    pub integrity_issues: Vec<String>,
    pub report_markdown: PathBuf,
    pub report_json: PathBuf,
    pub lean_version: String,
}

impl RunSummary {
    pub fn count(&self, outcome: Outcome) -> i128 {
        self.results.iter().filter(|r| r.outcome == outcome).count() as i128
    }

    pub fn metrics(&self) -> Json {
        Json::obj()
            .with("generated", Json::int(self.results.len() as i128))
            .with("verified", Json::int(self.count(Outcome::Verified)))
            .with("refuted", Json::int(self.count(Outcome::Refuted)))
            .with("inconclusive", Json::int(self.count(Outcome::Inconclusive)))
            .with("unformalized", Json::int(self.count(Outcome::Unformalized)))
            .with("skipped", Json::int(self.count(Outcome::Skipped)))
    }

    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("run_id", Json::str(&self.run_id))
            .with("metrics", self.metrics())
            .with(
                "results",
                Json::arr(self.results.iter().map(|r| {
                    Json::obj()
                        .with("id", Json::str(&r.id))
                        .with("outcome", Json::str(r.outcome.tag()))
                        .with("detail", Json::str(&r.detail))
                })),
            )
            .with(
                "integrity_issues",
                Json::arr(self.integrity_issues.iter().map(Json::str)),
            )
            .with(
                "report_markdown",
                Json::str(self.report_markdown.display().to_string()),
            )
            .with(
                "report_json",
                Json::str(self.report_json.display().to_string()),
            )
            .with("lean_version", Json::str(&self.lean_version))
    }
}

fn ensure(store: &mut Store, node: Node, note: &str) -> Result<(), StoreError> {
    if store.node(&node.id).is_some() {
        return Ok(());
    }
    let status = node.status;
    let mut node = node;
    node.revisions.push(crate::model::Revision {
        at: now_utc(),
        from: None,
        to: status,
        note: note.to_string(),
        actor: "athanor.seed".into(),
    });
    store.add_node(node)
}

/// Register the foundational verified results and definitions, idempotently.
#[allow(clippy::type_complexity)]
pub fn seed_foundations(store: &mut Store) -> Result<(), StoreError> {
    ensure(
        store,
        Node::new(
            "def:is-prime",
            Kind::Definition,
            "Mathematical primality",
            "n ≥ 2 and no divisor in [2, n).",
            "Athanor/Logic/Formula.lean",
            &now_utc(),
        )
        .with_domain(Domain::NumberTheory)
        .with_lean("Athanor.Logic.IsPrime : Nat → Prop")
        .with_status(Status::Formalized),
        "definition of IsPrime",
    )?;
    ensure(
        store,
        Node::new(
            "def:is-prime-test",
            Kind::Definition,
            "Executable primality test",
            "Trial division test `isPrimeB`, proved equivalent to `IsPrime`.",
            "Athanor/Logic/Formula.lean",
            &now_utc(),
        )
        .with_domain(Domain::NumberTheory)
        .with_lean("Athanor.Logic.isPrimeB : Nat → Bool")
        .with_status(Status::Formalized),
        "definition of isPrimeB",
    )?;
    ensure(
        store,
        Node::new(
            "ax:classical-choice",
            Kind::Axiom,
            "Classical choice",
            "The standard Lean axiom Classical.choice; recorded, never hidden.",
            "Lean core",
            &now_utc(),
        )
        .with_domain(Domain::Logic)
        .with_lean("Classical.choice : Nonempty α → α")
        .with_status(Status::Formalized),
        "recorded axiom",
    )?;

    let verified: [(&str, &str, &str, &str, &[&str], &str); 5] = [
        (
            "thm:eval-b-correct",
            "evalB soundness bridge",
            "If the computational evaluator returns true the formula holds; if it returns false the formula fails.",
            "∀ (f : Athanor.Logic.Formula) (env : Nat → Nat), (Athanor.Logic.evalB f env = some true → Athanor.Logic.holds f env) ∧ (Athanor.Logic.evalB f env = some false → ¬ Athanor.Logic.holds f env)",
            &["propext", "Quot.sound"],
            "Athanor.Logic.evalB_correct",
        ),
        (
            "thm:sum-first-odds",
            "Sum of the first n odd numbers",
            "2 * Σ_{i<n} i + n = n².",
            "∀ n : Nat, 2 * (List.range n).sum + n = n * n",
            &["propext", "Quot.sound"],
            "Athanor.Examples.sum_first_n_odds",
        ),
        (
            "thm:window-check-sound",
            "Bounded checks lift to windows",
            "If every point of a finite window satisfies a decidable predicate, the predicate holds throughout the window.",
            "∀ (p : Nat → Bool) (lo n : Nat), (List.range n).all (fun i => p (lo + i)) = true → ∀ k, lo ≤ k → k < lo + n → p k = true",
            &["propext", "Quot.sound"],
            "Athanor.Examples.window_check_sound",
        ),
        (
            "thm:prime-41",
            "41 is prime",
            "Kernel-checked instance of the primality predicate.",
            "Athanor.Logic.IsPrime 41",
            &["propext", "Quot.sound"],
            "Athanor.Examples.prime_41",
        ),
        (
            "thm:not-prime-1681",
            "1681 is composite",
            "41² = 1681 is not prime.",
            "¬ Athanor.Logic.IsPrime 1681",
            &["propext", "Quot.sound"],
            "Athanor.Examples.not_prime_1681",
        ),
    ];
    for (id, title, statement, lean, axioms, proof_name) in verified {
        ensure(
            store,
            Node::new(
                id,
                Kind::Theorem,
                title,
                statement,
                "Athanor/Examples/Foundation.lean",
                &now_utc(),
            )
            .with_domain(if id.contains("1681") || id.contains("prime") {
                Domain::NumberTheory
            } else {
                Domain::Logic
            })
            .with_lean(lean)
            .with_status(Status::FormallyVerified)
            .with_meta("axioms", Json::arr(axioms.iter().map(|a| Json::str(*a))))
            .with_meta("proof_name", Json::str(proof_name))
            .with_meta("trusted_file", Json::bool(true)),
            "kernel-verified foundation",
        )?;
        if let Some(node) = store.node_mut(id) {
            let artifact = "Athanor/Examples/Foundation.lean".to_string();
            if !node.artifacts.contains(&artifact) {
                node.artifacts.push(artifact);
            }
        }
    }

    ensure(
        store,
        Node::new(
            "thm:div-six-below-200",
            Kind::Theorem,
            "6 divides n³ − n for n < 200 (finite check)",
            "Kernel-checked exhaustive check of the universal conjecture on a finite window.",
            "Athanor/Examples/Foundation.lean",
            &now_utc(),
        )
        .with_domain(Domain::NumberTheory)
        .with_lean("(List.range 200).all (fun n => decide (6 ∣ n ^ 3 - n)) = true")
        .with_status(Status::FormallyVerified)
        .with_meta("axioms", Json::arr([Json::str("propext")]))
        .with_meta(
            "proof_name",
            Json::str("Athanor.Examples.div_six_below_200"),
        )
        .with_meta(
            "epistemic_note",
            Json::str("finite verification only; the universal claim remains open"),
        )
        .with_meta("trusted_file", Json::bool(true)),
        "kernel-verified finite lemma",
    )?;
    if let Some(node) = store.node_mut("thm:div-six-below-200") {
        node.artifacts
            .push("Athanor/Examples/Foundation.lean".into());
    }

    seed_graph_theory(store)?;

    let edges = [
        (
            "thm:eval-b-correct",
            "def:is-prime-test",
            Relation::UsesDefinition,
        ),
        (
            "thm:eval-b-correct",
            "def:is-prime",
            Relation::UsesDefinition,
        ),
        ("thm:prime-41", "def:is-prime", Relation::UsesDefinition),
        (
            "thm:not-prime-1681",
            "def:is-prime",
            Relation::UsesDefinition,
        ),
        (
            "thm:not-prime-1681",
            "def:is-prime-test",
            Relation::UsesDefinition,
        ),
    ];
    for (from, to, relation) in edges {
        store.add_edge(Edge::new(from, to, relation))?;
    }
    store.save()?;
    Ok(())
}

fn process_conjecture(
    store: &mut Store,
    verifier: &Verifier,
    c: &Conjecture,
    run_dir: &Path,
    prior: &BTreeMap<String, StrategyStat>,
    lemmas: &[archimedes::Lemma],
) -> Result<(ConjectureResult, Option<archimedes::ProofSearch>), StoreError> {
    if store.node(&c.id).is_some() {
        return Ok((
            ConjectureResult {
                id: c.id.clone(),
                outcome: Outcome::Skipped,
                detail: "already present in the knowledge graph".into(),
            },
            None,
        ));
    }
    let now = now_utc();
    store.add_node(
        Node::new(
            c.id.clone(),
            Kind::Conjecture,
            c.title.clone(),
            c.statement.clone(),
            format!("prometheus:{}", c.generator),
            &now,
        )
        .with_domain(c.domain)
        .with_lean(c.lean_statement.clone())
        .with_meta("rationale", Json::str(&c.rationale))
        .with_meta("generator", Json::str(&c.generator))
        .with_meta(
            "data_check",
            c.data_check
                .as_ref()
                .map(|d| d.to_json())
                .unwrap_or(Json::Null),
        )
        .with_meta("conjecture", c.to_json()),
    )?;

    // Knowledge compiler: the formal statement must elaborate before any
    // search is undertaken.
    let check = verifier
        .check_prop(&c.lean_statement, &format!("claim_{}", sanitize(&c.id)))
        .map_err(|e| StoreError::Corrupt(format!("verifier unavailable: {e}")))?;
    let node = store.node_mut(&c.id).unwrap();
    node.metadata
        .insert("formalization".into(), check.to_json());
    if !check.accepted {
        return Ok((
            ConjectureResult {
                id: c.id.clone(),
                outcome: Outcome::Unformalized,
                detail: check
                    .rejected_reason
                    .unwrap_or_else(|| "statement did not elaborate".into()),
            },
            None,
        ));
    }
    store.set_status(
        &c.id,
        Status::Formalized,
        "formal statement elaborated",
        "athanor.compiler",
    )?;
    store.set_status(
        &c.id,
        Status::UnderInvestigation,
        "falsification search opened",
        "athanor.eris",
    )?;

    let mut search = match (&c.body, &c.space) {
        (Some(body), Some(space)) => Eris::exhaustive(body, space, 3_000_000),
        // Statements outside the formula language (e.g. involving `List.sum`)
        // cannot be searched instance-by-instance, but an exact-arithmetic
        // data check over a recorded window is still computational *support*,
        // not proof. It unlocks the proof search without upgrading the status
        // beyond `experimentally_supported` on its own.
        _ => match &c.data_check {
            Some(dc) if dc.failures.is_empty() && dc.checked > 0 => {
                SearchOutcome::NoCounterexample {
                    examined: dc.checked,
                    space: format!("exact data check `{}`", dc.name),
                    undecided_instances: 0,
                }
            }
            _ => SearchOutcome::Undecided {
                reason: "no executable body for bounded search".into(),
            },
        },
    };
    let search_json = match &c.body {
        Some(body) => search.to_json(body),
        None => search.to_json(&crate::formula::Formula::Tru),
    };
    store
        .node_mut(&c.id)
        .unwrap()
        .metadata
        .insert("search".into(), search_json);

    // Second stage: deterministic random sampling. Exhaustive search is only
    // decisive inside its window; sampling explores a wider deterministic
    // trace without pretending to be exhaustive. Any witness found here still
    // needs a kernel-checked certificate.
    if matches!(search, SearchOutcome::NoCounterexample { .. }) {
        if let (Some(body), Some(space)) = (&c.body, &c.space) {
            if space.cardinality() >= 500 {
                let seed = seed_from_id(&c.id);
                let randomized = Eris::random(body, space, seed, 5_000);
                store
                    .node_mut(&c.id)
                    .unwrap()
                    .metadata
                    .insert("search_random".into(), randomized.to_json(body));
                if matches!(randomized, SearchOutcome::Counterexample(_)) {
                    search = randomized;
                }
            }
        }
    }

    match search {
        SearchOutcome::Counterexample(ce) => {
            let body = c.body.as_ref().unwrap();
            let cert_name = format!("refute_{}", sanitize(&c.id));
            let req = Eris::certificate_request(body, &ce, &cert_name);
            let report = verifier
                .verify(&req)
                .map_err(|e| StoreError::Corrupt(format!("verifier unavailable: {e}")))?;
            store
                .node_mut(&c.id)
                .unwrap()
                .metadata
                .insert("refutation_certificate".into(), report.to_json());
            if !report.accepted {
                store.set_status(
                    &c.id,
                    Status::Inconclusive,
                    "counterexample found but kernel certificate rejected; not claimed as refutation",
                    "athanor.eris",
                )?;
                return Ok((
                    ConjectureResult {
                        id: c.id.clone(),
                        outcome: Outcome::Inconclusive,
                        detail: format!(
                            "computational witness at {:?} rejected by kernel: {:?}",
                            ce.env, report.rejected_reason
                        ),
                    },
                    None,
                ));
            }
            store.set_status(
                &c.id,
                Status::Refuted,
                "kernel-checked counterexample certificate accepted",
                "athanor.eris",
            )?;
            let ce_id = format!("ce:{}", c.id);
            if store.node(&ce_id).is_none() {
                store.add_node(
                    Node::new(
                        ce_id.clone(),
                        Kind::Counterexample,
                        format!("Counterexample to {}", c.title),
                        format!(
                            "Witness {:?} violates the statement; evaluator returned false.",
                            ce.env
                        ),
                        "eris",
                        &now_utc(),
                    )
                    .with_domain(c.domain)
                    .with_meta(
                        "witness",
                        Json::arr(ce.env.iter().map(|v| Json::int(*v as i128))),
                    )
                    .with_meta(
                        "trace",
                        Json::arr(ce.trace.iter().map(|t| {
                            Json::obj()
                                .with("label", Json::str(&t.label))
                                .with("detail", Json::str(&t.detail))
                        })),
                    )
                    .with_meta("shrink_steps", Json::int(ce.shrink_steps as i128))
                    .with_meta("seed", Json::int(ce.seed as i128))
                    .with_meta("lean_verified", Json::bool(true)),
                )?;
            }
            store.add_edge(Edge::new(&ce_id, &c.id, Relation::Refutes))?;

            let thm_id = format!("thm:{}-refutation", c.id);
            if store.node(&thm_id).is_none() {
                let mut n = Node::new(
                    thm_id.clone(),
                    Kind::Theorem,
                    format!("Refutation certificate for {}", c.id),
                    format!(
                        "The evaluator returns false on the witness: `{}`",
                        req.statement
                    ),
                    report.source_path.clone(),
                    &now_utc(),
                )
                .with_domain(c.domain)
                .with_lean(req.statement.clone())
                .with_status(Status::FormallyVerified)
                .with_meta("proof_name", Json::str(&req.theorem_name))
                .with_meta("axioms", Json::arr(report.axioms.iter().map(Json::str)))
                .with_meta("verification", report.to_json());
                n.artifacts.push(report.source_path.clone());
                n.revisions.push(crate::model::Revision {
                    at: now_utc(),
                    from: None,
                    to: Status::FormallyVerified,
                    note: "kernel accepted the counterexample certificate".into(),
                    actor: "athanor.verification".into(),
                });
                store.add_node(n)?;
            }
            store.add_edge(Edge::new(&thm_id, &c.id, Relation::Refutes))?;
            store.add_edge(Edge::new(&thm_id, &ce_id, Relation::DerivedFrom))?;
            if contains_prime(body) {
                store.add_edge(Edge::new(
                    &thm_id,
                    "def:is-prime-test",
                    Relation::UsesDefinition,
                ))?;
                store.add_edge(Edge::new(&thm_id, "def:is-prime", Relation::UsesDefinition))?;
            }
            let _ = run_dir;
            Ok((
                ConjectureResult {
                    id: c.id.clone(),
                    outcome: Outcome::Refuted,
                    detail: format!(
                        "witness {:?}; certificate {} (axioms {:?})",
                        ce.env, report.source_path, report.axioms
                    ),
                },
                None,
            ))
        }
        SearchOutcome::NoCounterexample {
            examined,
            ref space,
            ..
        } => {
            store.set_status(
                &c.id,
                Status::ExperimentallySupported,
                &format!("no counterexample in window {space} ({examined} instances)"),
                "athanor.eris",
            )?;
            let proof = archimedes::search_statement_with_prior(
                verifier,
                &c.id,
                &c.lean_statement,
                &c.proof_hints,
                6,
                prior,
                lemmas,
                c.body.as_ref(),
            );
            store
                .node_mut(&c.id)
                .unwrap()
                .metadata
                .insert("proof_search".into(), proof.to_json());
            if proof.verified {
                store.set_status(
                    &c.id,
                    Status::ProofAttempted,
                    "portfolio found a kernel-accepted script",
                    "athanor.archimedes",
                )?;
                let proof_id = format!("proof:{}", c.id);
                if store.node(&proof_id).is_none() {
                    let winner = proof
                        .attempts
                        .get(proof.winner.unwrap_or(0))
                        .cloned()
                        .unwrap();
                    let mut n = Node::new(
                        proof_id.clone(),
                        Kind::Proof,
                        format!("Proof of {}", c.id),
                        format!(
                            "Proof of `{}` by kernel-accepted script (strategy `{}`).",
                            c.id, winner.strategy
                        ),
                        winner.source_path.clone(),
                        &now_utc(),
                    )
                    .with_domain(c.domain)
                    .with_meta("strategy", Json::str(&winner.strategy))
                    .with_meta("script", Json::str(&winner.script))
                    .with_meta("axioms", Json::arr(winner.axioms.iter().map(Json::str)))
                    .with_meta(
                        "minimized_script",
                        proof
                            .minimized_script
                            .as_ref()
                            .map(Json::str)
                            .unwrap_or(Json::Null),
                    );
                    n.artifacts.push(winner.source_path.clone());
                    store.add_node(n)?;
                }
                store.add_edge(Edge::new(&c.id, &proof_id, Relation::ProvenBy))?;
                store.add_edge(
                    Edge::new(&proof_id, &c.id, Relation::DerivedFrom)
                        .with_note("proof artifact is about this conjecture"),
                )?;
                if let Some(node) = store.node_mut(&c.id) {
                    node.artifacts.push(proof_id.clone());
                }
                store.set_status(
                    &c.id,
                    Status::FormallyVerified,
                    &format!(
                        "kernel accepted strategy `{}`",
                        proof
                            .winner
                            .and_then(|i| proof.attempts.get(i))
                            .map(|a| a.strategy.as_str())
                            .unwrap_or("?")
                    ),
                    "athanor.archimedes",
                )?;
                for lemma_id in &proof.used_lemmas {
                    store.add_edge(Edge::new(&c.id, lemma_id, Relation::DependsOn).with_note(
                        "lemma inlined as a local `have` and re-verified in this proof",
                    ))?;
                }
                // Independent rediscovery: if the same formal statement is
                // already established in the graph, record the equivalence.
                let twin = store
                    .graph()
                    .nodes
                    .iter()
                    .find(|n| {
                        n.id != c.id
                            && n.lean_statement.as_deref() == Some(c.lean_statement.as_str())
                    })
                    .map(|n| n.id.clone());
                if let Some(other) = twin {
                    store.add_edge(
                        Edge::new(&c.id, &other, Relation::EquivalentTo)
                            .with_note("identical formal statement rediscovered independently"),
                    )?;
                    store.add_edge(Edge::new(&other, &c.id, Relation::EquivalentTo))?;
                }
                store.save()?;
                Ok((
                    ConjectureResult {
                        id: c.id.clone(),
                        outcome: Outcome::Verified,
                        detail: format!("proof search: {} attempts", proof.attempts.len()),
                    },
                    Some(proof),
                ))
            } else {
                store.set_status(
                    &c.id,
                    Status::Inconclusive,
                    &format!(
                        "portfolio exhausted after {} attempts",
                        proof.attempts.len()
                    ),
                    "athanor.archimedes",
                )?;
                store.save()?;
                Ok((
                    ConjectureResult {
                        id: c.id.clone(),
                        outcome: Outcome::Inconclusive,
                        detail: format!(
                            "no proof in {} bounded attempts; bounded search found no counterexample in {space}",
                            proof.attempts.len()
                        ),
                    },
                    Some(proof),
                ))
            }
        }
        SearchOutcome::Undecided { reason } => {
            store.set_status(
                &c.id,
                Status::Inconclusive,
                &format!("search undecided: {reason}"),
                "athanor.eris",
            )?;
            store.save()?;
            Ok((
                ConjectureResult {
                    id: c.id.clone(),
                    outcome: Outcome::Inconclusive,
                    detail: reason,
                },
                None,
            ))
        }
    }
}

/// Audited graph-library facts that may be offered to proof search.
pub fn load_graph_facts(store: &Store) -> Vec<graphs::Fact> {
    let mut facts: Vec<graphs::Fact> = store
        .graph()
        .nodes
        .iter()
        .filter(|n| n.domain == Some(Domain::GraphTheory) && n.status == Status::FormallyVerified)
        .filter(|n| n.metadata.get("trusted_file").and_then(|v| v.as_bool()) == Some(true))
        .filter_map(|n| {
            let args = n.metadata.get("graph_fact_args")?.as_str()?;
            let proof = n.metadata.get("proof_name")?.as_str()?;
            Some(graphs::Fact::library(&n.id, proof, args))
        })
        .collect();
    facts.sort_by(|a, b| a.node_id.cmp(&b.node_id));
    // Discovered lemmas: graph conjectures already verified by the kernel,
    // with the exact accepted script, to be inlined and re-checked on reuse.
    let prefix = "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.WellFormed g n →";
    let mut discovered: Vec<graphs::Fact> = store
        .graph()
        .nodes
        .iter()
        .filter(|n| {
            n.kind == Kind::Conjecture
                && n.domain == Some(Domain::GraphTheory)
                && n.status == Status::FormallyVerified
        })
        .filter_map(|n| {
            let statement = n.lean_statement.as_deref()?;
            if !statement.starts_with(prefix) {
                return None;
            }
            let proof = store.node(&format!("proof:{}", n.id))?;
            let script = proof.metadata.get("script")?.as_str()?;
            Some(graphs::Fact::discovered(&n.id, statement, script))
        })
        .collect();
    discovered.sort_by(|a, b| a.node_id.cmp(&b.node_id));
    facts.extend(discovered);
    facts
}

const GRAPH_DEFS: [(&str, &str); 4] = [
    ("def:graph-well-formed", "WellFormed"),
    ("def:graph-degree-sum", "degreeSum"),
    ("def:graph-odd-count", "oddCount"),
    ("def:graph-loop-count", "loopCount"),
];

fn verifier_unavailable(e: crate::lean::LeanError) -> StoreError {
    StoreError::Corrupt(format!("verifier unavailable: {e}"))
}

/// PROMETHEUS → ERIS → ARCHIMEDES → kernel for one graph conjecture.
fn process_graph_conjecture(
    store: &mut Store,
    verifier: &Verifier,
    gc: &graphs::GraphConjecture,
    facts: &[graphs::Fact],
) -> Result<ConjectureResult, StoreError> {
    let rel = gc.relation;
    let id = rel.id();
    let lean = rel.lean_statement();
    if store.node(&id).is_some() {
        return Ok(ConjectureResult {
            id,
            outcome: Outcome::Skipped,
            detail: "already present in the knowledge graph".into(),
        });
    }
    store.add_node(
        Node::new(
            id.clone(),
            Kind::Conjecture,
            rel.english(),
            rel.english(),
            "prometheus:graph_invariant_relations",
            &now_utc(),
        )
        .with_domain(Domain::GraphTheory)
        .with_lean(lean.clone())
        .with_meta("generator", Json::str("graph_invariant_relations"))
        .with_meta(
            "rationale",
            Json::str(format!(
                "strongest template for this invariant pair that holds on all {} graphs of the training window",
                gc.training_instances
            )),
        )
        .with_meta("conjecture", gc.to_json()),
    )?;
    for (def, needle) in GRAPH_DEFS {
        if lean.contains(needle) && store.node(def).is_some() {
            store.add_edge(Edge::new(&id, def, Relation::UsesDefinition))?;
        }
    }

    let check = verifier
        .check_prop(&lean, &format!("claim_{}", sanitize(&id)))
        .map_err(verifier_unavailable)?;
    store
        .node_mut(&id)
        .unwrap()
        .metadata
        .insert("formalization".into(), check.to_json());
    if !check.accepted {
        store.save()?;
        return Ok(ConjectureResult {
            id,
            outcome: Outcome::Unformalized,
            detail: check
                .rejected_reason
                .unwrap_or_else(|| "statement did not elaborate".into()),
        });
    }
    store.set_status(
        &id,
        Status::Formalized,
        "formal statement elaborated",
        "athanor.compiler",
    )?;
    store.set_status(
        &id,
        Status::UnderInvestigation,
        "graph falsification opened on a validation window strictly larger than the training window",
        "athanor.eris",
    )?;

    let window = graphs::Window::VALIDATION;
    let seed = seed_from_id(&id);
    let search = graphs::falsify(rel, window, seed, 20_000);
    store
        .node_mut(&id)
        .unwrap()
        .metadata
        .insert("search".into(), search.to_json(rel, window));

    match search {
        graphs::GraphSearch::Counterexample { witness, .. } => {
            refute_graph_conjecture(store, verifier, rel, &id, &witness)
        }
        graphs::GraphSearch::NoCounterexample {
            exhaustive, random, ..
        } => {
            store.set_status(
                &id,
                Status::ExperimentallySupported,
                &format!(
                    "no counterexample: {exhaustive} exhaustive + {random} seeded random graphs"
                ),
                "athanor.eris",
            )?;
            prove_graph_conjecture(
                store,
                verifier,
                &id,
                &lean,
                facts,
                GraphEvidence { exhaustive, random },
                1,
                &[],
            )
        }
    }
}

fn refute_graph_conjecture(
    store: &mut Store,
    verifier: &Verifier,
    rel: graphs::Relation,
    id: &str,
    witness: &graphs::GraphWitness,
) -> Result<ConjectureResult, StoreError> {
    let req = graphs::certificate(rel, witness, &format!("refute_{}", sanitize(id)));
    let report = verifier.verify(&req).map_err(verifier_unavailable)?;
    store
        .node_mut(id)
        .unwrap()
        .metadata
        .insert("refutation_certificate".into(), report.to_json());
    if !report.accepted {
        store.set_status(
            id,
            Status::Inconclusive,
            "graph witness found but kernel certificate rejected; not claimed as refutation",
            "athanor.eris",
        )?;
        store.save()?;
        return Ok(ConjectureResult {
            id: id.to_string(),
            outcome: Outcome::Inconclusive,
            detail: format!(
                "witness {} on {} vertices rejected by kernel: {:?}",
                witness.lean_graph(),
                witness.vertices,
                report.rejected_reason
            ),
        });
    }
    store.set_status(
        id,
        Status::Refuted,
        "kernel-checked graph counterexample accepted",
        "athanor.eris",
    )?;
    let ce_id = format!("ce:{id}");
    if store.node(&ce_id).is_none() {
        store.add_node(
            Node::new(
                ce_id.clone(),
                Kind::Counterexample,
                format!("Counterexample to {id}"),
                format!(
                    "Edge list {} on {} vertices violates `{}`.",
                    witness.lean_graph(),
                    witness.vertices,
                    rel.lean_body()
                ),
                "eris:graphs",
                &now_utc(),
            )
            .with_domain(Domain::GraphTheory)
            .with_meta("witness", witness.to_json())
            .with_meta("lean_verified", Json::bool(true)),
        )?;
    }
    store.add_edge(Edge::new(&ce_id, id, Relation::Refutes))?;
    let thm_id = format!("thm:{id}-refutation");
    if store.node(&thm_id).is_none() {
        let mut n = Node::new(
            thm_id.clone(),
            Kind::Theorem,
            format!("Refutation certificate for {id}"),
            format!("Kernel-checked negation: `{}`", req.statement),
            report.source_path.clone(),
            &now_utc(),
        )
        .with_domain(Domain::GraphTheory)
        .with_lean(req.statement.clone())
        .with_status(Status::FormallyVerified)
        .with_meta("proof_name", Json::str(&req.theorem_name))
        .with_meta("axioms", Json::arr(report.axioms.iter().map(Json::str)))
        .with_meta("verification", report.to_json());
        n.artifacts.push(report.source_path.clone());
        n.revisions.push(crate::model::Revision {
            at: now_utc(),
            from: None,
            to: Status::FormallyVerified,
            note: "kernel accepted the graph counterexample certificate".into(),
            actor: "athanor.verification".into(),
        });
        store.add_node(n)?;
    }
    store.add_edge(Edge::new(&thm_id, id, Relation::Refutes))?;
    store.add_edge(Edge::new(&thm_id, &ce_id, Relation::DerivedFrom))?;
    if store.node("thm:well-formed-decidable").is_some() {
        store.add_edge(Edge::new(
            &thm_id,
            "thm:well-formed-decidable",
            Relation::DependsOn,
        ))?;
    }
    store.save()?;
    Ok(ConjectureResult {
        id: id.to_string(),
        outcome: Outcome::Refuted,
        detail: format!(
            "witness {} on {} vertices ({} phase); certificate {} (axioms {:?})",
            witness.lean_graph(),
            witness.vertices,
            witness.phase,
            report.source_path,
            report.axioms
        ),
    })
}

/// Search evidence carried into the proof stage, for the report text.
#[derive(Clone, Copy)]
struct GraphEvidence {
    exhaustive: u64,
    random: u64,
}

type GraphWinner = (String, Vec<String>, crate::lean::VerificationReport, String);

/// Proof stage for a graph conjecture.
///
/// `round` 1 runs right after falsification; round 2 re-attempts conjectures
/// left inconclusive, with lemmas discovered later in the run. Scripts already
/// tried are skipped, never re-counted.
#[allow(clippy::too_many_arguments)]
fn prove_graph_conjecture(
    store: &mut Store,
    verifier: &Verifier,
    id: &str,
    lean: &str,
    facts: &[graphs::Fact],
    evidence: GraphEvidence,
    round: u32,
    tried: &[String],
) -> Result<ConjectureResult, StoreError> {
    let GraphEvidence { exhaustive, random } = evidence;
    let facts: Vec<graphs::Fact> = facts.iter().filter(|f| f.node_id != id).cloned().collect();
    let facts = facts.as_slice();
    let mut attempts = Vec::new();
    let mut winner: Option<GraphWinner> = None;
    for (k, (name, script, used)) in graphs::strategies(facts).into_iter().enumerate() {
        if tried.contains(&script) {
            continue;
        }
        let req = ProofRequest {
            theorem_name: format!("{}_r{round}_g{k}", sanitize(id)),
            statement: lean.to_string(),
            script,
        };
        let report = verifier.verify(&req).map_err(verifier_unavailable)?;
        attempts.push(
            Json::obj()
                .with("strategy", Json::str(&name))
                .with("script", Json::str(&req.script))
                .with("facts", Json::arr(used.iter().map(Json::str)))
                .with("verification", report.to_json()),
        );
        if report.accepted {
            winner = Some((name, used, report, req.script.clone()));
            break;
        }
    }
    // Dependency minimisation: drop facts one at a time and keep a smaller
    // set only if the kernel still accepts the proof. The recorded DependsOn
    // edges then reflect what the accepted proof actually needs.
    if let Some((strategy, used, report, script)) = winner.take() {
        let mut keep: Vec<graphs::Fact> = facts
            .iter()
            .filter(|f| used.contains(&f.node_id))
            .cloned()
            .collect();
        let mut best = (strategy, used, report, script);
        let mut k = 0;
        while keep.len() > 1 && k < keep.len() {
            let mut trial = keep.clone();
            trial.remove(k);
            let req = ProofRequest {
                theorem_name: format!("{}_r{round}_min{}", sanitize(id), attempts.len()),
                statement: lean.to_string(),
                script: graphs::fact_script(&trial),
            };
            let report = verifier.verify(&req).map_err(verifier_unavailable)?;
            let ids: Vec<String> = trial.iter().map(|f| f.node_id.clone()).collect();
            attempts.push(
                Json::obj()
                    .with("strategy", Json::str("graph_minimise_facts"))
                    .with("script", Json::str(&req.script))
                    .with("facts", Json::arr(ids.iter().map(Json::str)))
                    .with("verification", report.to_json()),
            );
            if report.accepted {
                keep = trial;
                let script = req.script.clone();
                best = (format!("{} (minimised)", best.0), ids, report, script);
            } else {
                k += 1;
            }
        }
        winner = Some(best);
    }
    let n_attempts = attempts.len();
    let key = if round == 1 {
        "proof_search".to_string()
    } else {
        format!("proof_search_round{round}")
    };
    store
        .node_mut(id)
        .unwrap()
        .metadata
        .insert(key, Json::arr(attempts));
    let Some((strategy, used, report, script)) = winner else {
        if store.node(id).map(|n| n.status) != Some(Status::Inconclusive) {
            store.set_status(
                id,
                Status::Inconclusive,
                &format!("graph portfolio exhausted after {n_attempts} attempts"),
                "athanor.archimedes",
            )?;
        }
        store.save()?;
        return Ok(ConjectureResult {
            id: id.to_string(),
            outcome: Outcome::Inconclusive,
            detail: format!(
                "no proof after round {round} ({n_attempts} new attempts); no counterexample in {exhaustive} exhaustive + {random} random graphs"
            ),
        });
    };
    store.set_status(
        id,
        Status::ProofAttempted,
        "graph portfolio found a kernel-accepted script",
        "athanor.archimedes",
    )?;
    let proof_id = format!("proof:{id}");
    if store.node(&proof_id).is_none() {
        let mut n = Node::new(
            proof_id.clone(),
            Kind::Proof,
            format!("Proof of {id}"),
            format!("Proof of `{id}` by kernel-accepted script (strategy `{strategy}`)."),
            report.source_path.clone(),
            &now_utc(),
        )
        .with_domain(Domain::GraphTheory)
        .with_meta("strategy", Json::str(&strategy))
        .with_meta("script", Json::str(&script))
        .with_meta("round", Json::int(round as i128))
        .with_meta("axioms", Json::arr(report.axioms.iter().map(Json::str)))
        .with_meta("verification", report.to_json());
        n.artifacts.push(report.source_path.clone());
        store.add_node(n)?;
    }
    store.add_edge(Edge::new(id, &proof_id, Relation::ProvenBy))?;
    store.add_edge(Edge::new(&proof_id, id, Relation::DerivedFrom))?;
    if let Some(node) = store.node_mut(id) {
        node.artifacts.push(proof_id.clone());
    }
    for fact in &used {
        let note = if fact.starts_with("conj:") {
            "discovered lemma inlined with its proof and re-verified in the accepted proof"
        } else {
            "library fact instantiated as a hypothesis in the accepted proof"
        };
        store.add_edge(Edge::new(id, fact, Relation::DependsOn).with_note(note))?;
    }
    store.set_status(
        id,
        Status::FormallyVerified,
        &format!("kernel accepted strategy `{strategy}`"),
        "athanor.archimedes",
    )?;
    // Rediscovery: an identical formal statement already in the graph.
    let twin = store
        .graph()
        .nodes
        .iter()
        .find(|n| n.id != id && n.lean_statement.as_deref() == Some(lean))
        .map(|n| n.id.clone());
    if let Some(other) = twin {
        store
            .add_edge(Edge::new(id, &other, Relation::EquivalentTo).with_note(
                "identical formal statement already in the graph: rediscovery, not new",
            ))?;
        store.add_edge(Edge::new(&other, id, Relation::EquivalentTo))?;
    }
    store.save()?;
    Ok(ConjectureResult {
        id: id.to_string(),
        outcome: Outcome::Verified,
        detail: format!(
            "round {round}: {n_attempts} kernel checks; facts needed: {}",
            if used.is_empty() {
                "none".to_string()
            } else {
                used.join(", ")
            }
        ),
    })
}

fn seed_from_id(id: &str) -> u64 {
    let digest = crate::artifact_hash(id.as_bytes());
    u64::from_str_radix(digest.trim_start_matches("fnv1a64:"), 16).unwrap_or(1) | 1
}

fn sanitize(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn contains_prime(f: &crate::formula::Formula) -> bool {
    use crate::formula::Formula::*;
    match f {
        Prime(_) => true,
        Neg(a) | AllNat { body: a, .. } | ExistsNat { body: a, .. } => contains_prime(a),
        AllBelow { body, .. } | ExistsBelow { body, .. } => contains_prime(body),
        Conj(a, b) | Disj(a, b) | Impl(a, b) | Iff(a, b) => contains_prime(a) || contains_prime(b),
        _ => false,
    }
}

/// Reconstruct the reusable lemma library from the persistent graph.
///
/// Only nodes that are `formally_verified`, universal, and carry a recorded
/// proof script are eligible. The script is recompiled inside any later proof
/// that uses the lemma, so persistence does not weaken the trust boundary.
pub fn load_lemmas(store: &Store) -> Vec<archimedes::Lemma> {
    let mut out = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for node in &store.graph().nodes {
        if node.status != Status::FormallyVerified {
            continue;
        }
        let Some(statement) = &node.lean_statement else {
            continue;
        };
        if !statement.contains('∀') {
            continue;
        }
        let script = node
            .metadata
            .get("proof_search")
            .and_then(|p| p.get("minimized_script"))
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
            .or_else(|| {
                store
                    .node(&format!("proof:{}", node.id))
                    .and_then(|p| p.metadata.get("minimized_script"))
                    .and_then(|v| v.as_str())
                    .map(|s| s.to_string())
            })
            .or_else(|| {
                store
                    .node(&format!("proof:{}", node.id))
                    .and_then(|p| p.metadata.get("script"))
                    .and_then(|v| v.as_str())
                    .map(|s| s.to_string())
            });
        let Some(script) = script else { continue };
        if script.trim().is_empty() {
            continue;
        }
        if !seen.insert(statement.clone()) {
            continue;
        }
        let body = node
            .metadata
            .get("conjecture")
            .and_then(|c| c.get("body"))
            .and_then(|b| crate::formula::Formula::from_json(b).ok());
        out.push(archimedes::Lemma {
            id: node.id.clone(),
            statement: statement.clone(),
            script,
            body,
        });
    }
    out
}

pub fn run(config: &PipelineConfig) -> Result<RunSummary, Box<dyn std::error::Error>> {
    fs::create_dir_all(&config.artifact_dir)?;
    let mut store = Store::open(&config.store_dir)?;
    seed_foundations(&mut store)?;
    let mut prior = janus::load_stats(&config.strategy_stats_path);
    let toolchain = Toolchain::detect(config.lean_root.as_deref())?;
    let lean_version = toolchain.lean_version();
    let verifier = Verifier::new(toolchain, config.artifact_dir.join("verification"))?;

    // Kernel audit of the seeded foundations before anything builds on them.
    let audits = audit_foundations(&store, &verifier)?;
    let audit_failures: Vec<String> = audits
        .iter()
        .filter(|(_, a)| !a.consistent())
        .map(|(id, a)| {
            format!(
                "foundation audit failed for {id} ({}): statement_matches={} axioms={:?} recorded_match={}",
                a.proof_name, a.statement_matches, a.axioms, a.axioms_match
            )
        })
        .collect();

    let run_id = format!(
        "run-{}",
        sanitize(&now_utc().replace('T', "-").replace('Z', ""))
    );
    let run_dir = config.artifact_dir.join("runs").join(&run_id);
    fs::create_dir_all(run_dir.join("experiments"))?;
    fs::create_dir_all(run_dir.join("conjectures"))?;
    fs::write(
        run_dir.join("foundation_audit.json"),
        Json::arr(
            audits
                .iter()
                .map(|(id, a)| a.to_json().with("id", Json::str(id))),
        )
        .to_pretty(),
    )?;

    // DAEDALUS: reproducible experiments.
    let mut experiment_ids = Vec::new();
    for experiment in daedalus::suite() {
        let path = run_dir
            .join("experiments")
            .join(format!("{}.json", sanitize(&experiment.spec.id)));
        fs::write(&path, experiment.to_json().to_pretty())?;
        if store.node(&experiment.spec.id).is_none() {
            let mut node = Node::new(
                experiment.spec.id.clone(),
                Kind::Experiment,
                experiment.spec.title.clone(),
                experiment.spec.algorithm.clone(),
                "daedalus",
                &experiment.started_at,
            )
            .with_domain(Domain::NumberTheory)
            .with_meta("experiment", experiment.to_json());
            node.artifacts.push(path.display().to_string());
            store.add_node(node)?;
        }
        experiment_ids.push(experiment.spec.id.clone());
    }
    store.save()?;

    // PROMETHEUS → ERIS → ARCHIMEDES → kernel, for every candidate.
    let mut results = Vec::new();
    let mut searches = Vec::new();
    let mut lemmas: Vec<archimedes::Lemma> = load_lemmas(&store);
    for conj in conjecture::generate_all() {
        let (result, search) =
            process_conjecture(&mut store, &verifier, &conj, &run_dir, &prior, &lemmas)?;
        let path = run_dir
            .join("conjectures")
            .join(format!("{}.json", sanitize(&conj.id)));
        fs::write(
            &path,
            Json::obj()
                .with("conjecture", conj.to_json())
                .with("outcome", Json::str(result.outcome.tag()))
                .with("detail", Json::str(&result.detail))
                .to_pretty(),
        )?;
        if let Some(s) = search {
            if result.outcome == Outcome::Verified {
                let script = s.minimized_script.clone().or_else(|| {
                    s.winner
                        .and_then(|i| s.attempts.get(i))
                        .map(|a| a.script.clone())
                });
                if let Some(script) = script {
                    lemmas.push(archimedes::Lemma {
                        id: conj.id.clone(),
                        statement: conj.lean_statement.clone(),
                        script,
                        body: conj.body.clone(),
                    });
                }
            }
            searches.push(s);
        }
        results.push(result);
    }
    // Graph theory: invariant relations proposed from a training window,
    // falsified on a strictly larger validation window plus seeded random
    // graphs, decided by the kernel.
    let graph_candidates = graphs::generate(graphs::Window::TRAINING);
    let mut graph_results: Vec<ConjectureResult> = Vec::new();
    for gc in &graph_candidates {
        // Facts are reloaded so lemmas verified earlier in the run are offered.
        let facts = load_graph_facts(&store);
        let result = process_graph_conjecture(&mut store, &verifier, gc, &facts)?;
        let path = run_dir
            .join("conjectures")
            .join(format!("{}.json", sanitize(&result.id)));
        fs::write(
            &path,
            Json::obj()
                .with("conjecture", gc.to_json())
                .with("outcome", Json::str(result.outcome.tag()))
                .with("detail", Json::str(&result.detail))
                .to_pretty(),
        )?;
        graph_results.push(result);
    }
    // Round 2 (lemma reuse): re-attempt inconclusive graph conjectures with
    // every lemma discovered in round 1. Only unseen scripts are tried.
    for result in graph_results.iter_mut() {
        if result.outcome != Outcome::Inconclusive {
            continue;
        }
        let Some(node) = store.node(&result.id) else {
            continue;
        };
        let Some(lean) = node.lean_statement.clone() else {
            continue;
        };
        let tried: Vec<String> = node
            .metadata
            .get("proof_search")
            .and_then(|v| v.as_arr())
            .map(|a| {
                a.iter()
                    .filter_map(|x| x.get("script").and_then(|s| s.as_str()).map(String::from))
                    .collect()
            })
            .unwrap_or_default();
        let (exhaustive, random) = node
            .metadata
            .get("search")
            .map(|s| {
                let n = |k: &str| s.get(k).and_then(|v| v.as_i128()).unwrap_or(0) as u64;
                (n("exhaustive_instances"), n("random_instances"))
            })
            .unwrap_or((0, 0));
        let facts = load_graph_facts(&store);
        let id = result.id.clone();
        *result = prove_graph_conjecture(
            &mut store,
            &verifier,
            &id,
            &lean,
            &facts,
            GraphEvidence { exhaustive, random },
            2,
            &tried,
        )?;
    }
    results.extend(graph_results);

    if store.node("conj:div-six").is_some() && store.node("thm:div-six-below-200").is_some() {
        store.add_edge(
            Edge::new("thm:div-six-below-200", "conj:div-six", Relation::Supports).with_note(
                "exhaustive kernel check for n < 200; the universal statement remains unproven",
            ),
        )?;
    }
    store.save()?;

    let janus_report = janus::report(&searches);
    fs::write(run_dir.join("janus.json"), janus_report.to_pretty())?;
    janus::merge_stats(&mut prior, &searches);
    janus::save_stats(&config.strategy_stats_path, &prior)?;

    let meta = Json::obj()
        .with("run_id", Json::str(&run_id))
        .with("generated_at", Json::str(now_utc()))
        .with("lean_version", Json::str(&lean_version))
        .with("policy_source", Json::str(&verifier.policy.source))
        .with(
            "foundation_audit",
            Json::obj()
                .with("checked", Json::int(audits.len() as i128))
                .with("inconsistent", Json::int(audit_failures.len() as i128)),
        )
        .with(
            "experiments",
            Json::arr(experiment_ids.iter().map(Json::str)),
        )
        .with(
            "metrics",
            Json::obj()
                .with("generated", Json::int(results.len() as i128))
                .with(
                    "verified",
                    Json::int(
                        results
                            .iter()
                            .filter(|r| r.outcome == Outcome::Verified)
                            .count() as i128,
                    ),
                )
                .with(
                    "refuted",
                    Json::int(
                        results
                            .iter()
                            .filter(|r| r.outcome == Outcome::Refuted)
                            .count() as i128,
                    ),
                )
                .with(
                    "counterexamples",
                    Json::int(
                        results
                            .iter()
                            .filter(|r| r.outcome == Outcome::Refuted)
                            .count() as i128,
                    ),
                )
                .with(
                    "formalized",
                    Json::int(
                        results
                            .iter()
                            .filter(|r| r.outcome != Outcome::Unformalized)
                            .count() as i128,
                    ),
                )
                .with(
                    "inconclusive",
                    Json::int(
                        results
                            .iter()
                            .filter(|r| r.outcome == Outcome::Inconclusive)
                            .count() as i128,
                    ),
                ),
        );

    let mut subjects: Vec<String> = results.iter().map(|r| r.id.clone()).collect();
    for r in &results {
        if r.outcome == Outcome::Refuted {
            subjects.push(format!("ce:{}", r.id));
            subjects.push(format!("thm:{}-refutation", r.id));
        }
        if r.outcome == Outcome::Verified {
            subjects.push(format!("proof:{}", r.id));
        }
    }

    let report_md = hermes::research_report(&store, &subjects, &meta);
    let report_json = hermes::research_report_json(&store, &subjects, &meta);
    let report_markdown = run_dir.join("report.md");
    let report_json_path = run_dir.join("report.json");
    fs::write(&report_markdown, &report_md)?;
    fs::write(&report_json_path, report_json.to_pretty())?;

    let mut integrity_issues = store.integrity();
    integrity_issues.extend(audit_failures);
    store.save()?;

    Ok(RunSummary {
        foundations_audited: audits.len(),
        run_id,
        results,
        integrity_issues,
        report_markdown,
        report_json: report_json_path,
        lean_version,
    })
}
