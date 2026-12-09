//! Core epistemic model, mirrored from `Athanor/Core/Epistemic.lean`.
//!
//! The Lean module is the source of truth for the transition relation. This
//! mirror exists so that the orchestrator can validate transitions *before*
//! writing them, and a test in `tests/integration.rs` compares the two
//! implementations pair-by-pair using the CLI output of the trusted core.

use crate::json::Json;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Status {
    Proposed,
    Formalized,
    UnderInvestigation,
    ExperimentallySupported,
    ProofAttempted,
    FormallyVerified,
    Refuted,
    Inconclusive,
    Open,
    AxiomDependent,
}

impl Status {
    pub const ALL: [Status; 10] = [
        Status::Proposed,
        Status::Formalized,
        Status::UnderInvestigation,
        Status::ExperimentallySupported,
        Status::ProofAttempted,
        Status::FormallyVerified,
        Status::Refuted,
        Status::Inconclusive,
        Status::Open,
        Status::AxiomDependent,
    ];

    pub fn tag(self) -> &'static str {
        match self {
            Status::Proposed => "proposed",
            Status::Formalized => "formalized",
            Status::UnderInvestigation => "under_investigation",
            Status::ExperimentallySupported => "experimentally_supported",
            Status::ProofAttempted => "proof_attempted",
            Status::FormallyVerified => "formally_verified",
            Status::Refuted => "refuted",
            Status::Inconclusive => "inconclusive",
            Status::Open => "open",
            Status::AxiomDependent => "axiom_dependent",
        }
    }

    pub fn parse(s: &str) -> Option<Status> {
        Status::ALL.into_iter().find(|x| x.tag() == s)
    }

    /// Mirror of `Athanor.Core.canTransition`. Kept byte-for-byte in spirit
    /// with the Lean definition; parity is enforced by an integration test.
    pub fn can_transition(self, to: Status) -> bool {
        if self == to {
            return true;
        }
        use Status::*;
        matches!(
            (self, to),
            (Proposed, Formalized)
                | (Proposed, Open)
                | (Formalized, UnderInvestigation)
                | (Formalized, Open)
                | (UnderInvestigation, ExperimentallySupported)
                | (UnderInvestigation, ProofAttempted)
                | (UnderInvestigation, Refuted)
                | (UnderInvestigation, Inconclusive)
                | (UnderInvestigation, Open)
                | (ExperimentallySupported, ProofAttempted)
                | (ExperimentallySupported, Refuted)
                | (ExperimentallySupported, Inconclusive)
                | (ProofAttempted, FormallyVerified)
                | (ProofAttempted, AxiomDependent)
                | (ProofAttempted, Refuted)
                | (ProofAttempted, Inconclusive)
                | (ProofAttempted, Open)
                | (FormallyVerified, AxiomDependent)
                | (AxiomDependent, FormallyVerified)
                | (AxiomDependent, Open)
                | (Inconclusive, UnderInvestigation)
                | (Inconclusive, ProofAttempted)
                | (Inconclusive, Refuted)
                | (Inconclusive, Open)
                | (Open, UnderInvestigation)
        )
    }

    pub fn is_conclusive(self) -> bool {
        matches!(
            self,
            Status::FormallyVerified | Status::Refuted | Status::AxiomDependent
        )
    }

    /// Only objects in this status must carry a Lean statement.
    pub fn requires_formal_statement(self) -> bool {
        matches!(
            self,
            Status::FormallyVerified | Status::AxiomDependent | Status::Refuted
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    Definition,
    Theorem,
    Lemma,
    Conjecture,
    Proof,
    Counterexample,
    Structure,
    Axiom,
    ResearchProblem,
    Experiment,
}

impl Kind {
    pub const ALL: [Kind; 10] = [
        Kind::Definition,
        Kind::Theorem,
        Kind::Lemma,
        Kind::Conjecture,
        Kind::Proof,
        Kind::Counterexample,
        Kind::Structure,
        Kind::Axiom,
        Kind::ResearchProblem,
        Kind::Experiment,
    ];

    pub fn tag(self) -> &'static str {
        match self {
            Kind::Definition => "definition",
            Kind::Theorem => "theorem",
            Kind::Lemma => "lemma",
            Kind::Conjecture => "conjecture",
            Kind::Proof => "proof",
            Kind::Counterexample => "counterexample",
            Kind::Structure => "structure",
            Kind::Axiom => "axiom",
            Kind::ResearchProblem => "research_problem",
            Kind::Experiment => "experiment",
        }
    }

    pub fn parse(s: &str) -> Option<Kind> {
        Kind::ALL.into_iter().find(|x| x.tag() == s)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Domain {
    NumberTheory,
    Combinatorics,
    GraphTheory,
    Algebra,
    DiscreteMath,
    Analysis,
    Logic,
}

impl Domain {
    pub fn tag(self) -> &'static str {
        match self {
            Domain::NumberTheory => "number_theory",
            Domain::Combinatorics => "combinatorics",
            Domain::GraphTheory => "graph_theory",
            Domain::Algebra => "algebra",
            Domain::DiscreteMath => "discrete_math",
            Domain::Analysis => "analysis",
            Domain::Logic => "logic",
        }
    }

    pub fn parse(s: &str) -> Option<Domain> {
        [
            Domain::NumberTheory,
            Domain::Combinatorics,
            Domain::GraphTheory,
            Domain::Algebra,
            Domain::DiscreteMath,
            Domain::Analysis,
            Domain::Logic,
        ]
        .into_iter()
        .find(|x| x.tag() == s)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Relation {
    DependsOn,
    Generalizes,
    Specializes,
    Contradicts,
    Supports,
    Refutes,
    EquivalentTo,
    UsesDefinition,
    ProvenBy,
    DerivedFrom,
}

impl Relation {
    pub const ALL: [Relation; 10] = [
        Relation::DependsOn,
        Relation::Generalizes,
        Relation::Specializes,
        Relation::Contradicts,
        Relation::Supports,
        Relation::Refutes,
        Relation::EquivalentTo,
        Relation::UsesDefinition,
        Relation::ProvenBy,
        Relation::DerivedFrom,
    ];

    pub fn tag(self) -> &'static str {
        match self {
            Relation::DependsOn => "depends_on",
            Relation::Generalizes => "generalizes",
            Relation::Specializes => "specializes",
            Relation::Contradicts => "contradicts",
            Relation::Supports => "supports",
            Relation::Refutes => "refutes",
            Relation::EquivalentTo => "equivalent_to",
            Relation::UsesDefinition => "uses_definition",
            Relation::ProvenBy => "proven_by",
            Relation::DerivedFrom => "derived_from",
        }
    }

    pub fn parse(s: &str) -> Option<Relation> {
        Relation::ALL.into_iter().find(|x| x.tag() == s)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Revision {
    pub at: String,
    pub from: Option<Status>,
    pub to: Status,
    pub note: String,
    pub actor: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub id: String,
    pub kind: Kind,
    pub title: String,
    pub domain: Option<Domain>,
    pub statement: String,
    pub lean_statement: Option<String>,
    pub status: Status,
    pub source: String,
    pub created_at: String,
    pub updated_at: String,
    /// Dependency edges are stored both explicitly in `edges` and as a
    /// denormalised convenience list on the node. Integrity checking requires
    /// the two to agree.
    pub deps: Vec<String>,
    pub artifacts: Vec<String>,
    pub revisions: Vec<Revision>,
    pub metadata: BTreeMap<String, Json>,
}

impl Node {
    pub fn new(
        id: impl Into<String>,
        kind: Kind,
        title: impl Into<String>,
        statement: impl Into<String>,
        source: impl Into<String>,
        now: &str,
    ) -> Node {
        Node {
            id: id.into(),
            kind,
            title: title.into(),
            domain: None,
            statement: statement.into(),
            lean_statement: None,
            status: Status::Proposed,
            source: source.into(),
            created_at: now.to_string(),
            updated_at: now.to_string(),
            deps: Vec::new(),
            artifacts: Vec::new(),
            revisions: Vec::new(),
            metadata: BTreeMap::new(),
        }
    }

    pub fn with_domain(mut self, d: Domain) -> Node {
        self.domain = Some(d);
        self
    }

    pub fn with_lean(mut self, s: impl Into<String>) -> Node {
        self.lean_statement = Some(s.into());
        self
    }

    pub fn with_status(mut self, s: Status) -> Node {
        self.status = s;
        self
    }

    pub fn with_meta(mut self, k: impl Into<String>, v: Json) -> Node {
        self.metadata.insert(k.into(), v);
        self
    }

    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("id", Json::str(&self.id))
            .with("kind", Json::str(self.kind.tag()))
            .with("title", Json::str(&self.title))
            .with(
                "domain",
                self.domain
                    .map(|d| Json::str(d.tag()))
                    .unwrap_or(Json::Null),
            )
            .with("statement", Json::str(&self.statement))
            .with(
                "lean_statement",
                self.lean_statement
                    .as_ref()
                    .map(Json::str)
                    .unwrap_or(Json::Null),
            )
            .with("status", Json::str(self.status.tag()))
            .with("source", Json::str(&self.source))
            .with("created_at", Json::str(&self.created_at))
            .with("updated_at", Json::str(&self.updated_at))
            .with("deps", Json::arr(self.deps.iter().map(Json::str)))
            .with("artifacts", Json::arr(self.artifacts.iter().map(Json::str)))
            .with(
                "revisions",
                Json::arr(self.revisions.iter().map(|r| r.to_json())),
            )
            .with("metadata", Json::Obj(self.metadata.clone()))
    }

    pub fn from_json(v: &Json) -> Result<Node, String> {
        let obj = v
            .as_obj()
            .ok_or_else(|| "node must be an object".to_string())?;
        let get_str = |k: &str| -> Result<String, String> {
            obj.get(k)
                .and_then(|x| x.as_str())
                .map(|s| s.to_string())
                .ok_or_else(|| format!("node missing string field {k}"))
        };
        let kind = Kind::parse(&get_str("kind")?)
            .ok_or_else(|| format!("unknown node kind {:?}", obj.get("kind")))?;
        let status =
            Status::parse(&get_str("status")?).ok_or_else(|| "unknown status".to_string())?;
        let domain = match obj.get("domain").and_then(|x| x.as_str()) {
            Some(t) => Some(Domain::parse(t).ok_or_else(|| "unknown domain".to_string())?),
            None => None,
        };
        let lean_statement = obj
            .get("lean_statement")
            .and_then(|x| x.as_str())
            .map(|s| s.to_string());
        let string_list = |k: &str| -> Vec<String> {
            obj.get(k)
                .and_then(|x| x.as_arr())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|x| x.as_str().map(|s| s.to_string()))
                        .collect()
                })
                .unwrap_or_default()
        };
        let revisions = obj
            .get("revisions")
            .and_then(|x| x.as_arr())
            .map(|arr| {
                arr.iter()
                    .filter_map(|x| Revision::from_json(x).ok())
                    .collect()
            })
            .unwrap_or_default();
        let metadata = obj
            .get("metadata")
            .and_then(|x| x.as_obj())
            .cloned()
            .unwrap_or_default();
        Ok(Node {
            id: get_str("id")?,
            kind,
            title: get_str("title")?,
            domain,
            statement: get_str("statement")?,
            lean_statement,
            status,
            source: get_str("source")?,
            created_at: get_str("created_at")?,
            updated_at: get_str("updated_at")?,
            deps: string_list("deps"),
            artifacts: string_list("artifacts"),
            revisions,
            metadata,
        })
    }
}

impl Revision {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("at", Json::str(&self.at))
            .with(
                "from",
                self.from.map(|s| Json::str(s.tag())).unwrap_or(Json::Null),
            )
            .with("to", Json::str(self.to.tag()))
            .with("note", Json::str(&self.note))
            .with("actor", Json::str(&self.actor))
    }

    pub fn from_json(v: &Json) -> Result<Revision, String> {
        let obj = v
            .as_obj()
            .ok_or_else(|| "revision must be object".to_string())?;
        let from = match obj.get("from").and_then(|x| x.as_str()) {
            Some(t) => Some(Status::parse(t).ok_or_else(|| "bad status".to_string())?),
            None => None,
        };
        Ok(Revision {
            at: obj
                .get("at")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string(),
            from,
            to: obj
                .get("to")
                .and_then(|x| x.as_str())
                .and_then(Status::parse)
                .ok_or_else(|| "bad revision status".to_string())?,
            note: obj
                .get("note")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string(),
            actor: obj
                .get("actor")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string(),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub from: String,
    pub to: String,
    pub relation: Relation,
    pub note: String,
}

impl Edge {
    pub fn new(from: impl Into<String>, to: impl Into<String>, relation: Relation) -> Edge {
        Edge {
            from: from.into(),
            to: to.into(),
            relation,
            note: String::new(),
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Edge {
        self.note = note.into();
        self
    }

    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("from", Json::str(&self.from))
            .with("to", Json::str(&self.to))
            .with("relation", Json::str(self.relation.tag()))
            .with("note", Json::str(&self.note))
    }

    pub fn from_json(v: &Json) -> Result<Edge, String> {
        let obj = v
            .as_obj()
            .ok_or_else(|| "edge must be object".to_string())?;
        let s = |k: &str| -> Result<String, String> {
            obj.get(k)
                .and_then(|x| x.as_str())
                .map(|s| s.to_string())
                .ok_or_else(|| format!("edge missing {k}"))
        };
        Ok(Edge {
            from: s("from")?,
            to: s("to")?,
            relation: Relation::parse(&s("relation")?)
                .ok_or_else(|| "unknown relation".to_string())?,
            note: obj
                .get("note")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string(),
        })
    }
}

/// Normalisation used only for duplicate detection (never for verification).
pub fn normalize_statement(s: &str) -> String {
    s.replace('\n', " ")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tag_roundtrip() {
        for s in Status::ALL {
            assert_eq!(Status::parse(s.tag()), Some(s));
        }
        for k in Kind::ALL {
            assert_eq!(Kind::parse(k.tag()), Some(k));
        }
        for r in Relation::ALL {
            assert_eq!(Relation::parse(r.tag()), Some(r));
        }
    }

    #[test]
    fn epistemic_invariants() {
        assert!(!Status::ExperimentallySupported.can_transition(Status::FormallyVerified));
        assert!(!Status::Proposed.can_transition(Status::FormallyVerified));
        assert!(!Status::Proposed.can_transition(Status::Refuted));
        assert!(!Status::Refuted.can_transition(Status::UnderInvestigation));
        assert!(Status::Refuted.can_transition(Status::Refuted));
        assert!(Status::ProofAttempted.can_transition(Status::FormallyVerified));
        assert!(!Status::Inconclusive.can_transition(Status::FormallyVerified));
    }

    #[test]
    fn normalization_collapses_whitespace_and_case() {
        assert_eq!(normalize_statement("  A  B\n C "), "a b c");
    }
}
