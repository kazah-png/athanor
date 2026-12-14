//! Domain-independent research loop interface.
//!
//! A [`Candidate`] is a conjecture from some domain (graphs, integer
//! sequences, …) that knows how to state itself in Lean, how to search for a
//! counterexample, how to turn a witness into a kernel certificate, and which
//! shape-derived proof strategies apply to it. The pipeline drives every
//! candidate through the same epistemic state machine, so the rules for
//! "verified" and "refuted" exist in one place only.

use crate::json::Json;
use crate::lean::ProofRequest;
use crate::model::Domain;

/// Result of a domain-specific falsification search.
pub enum Falsification {
    /// A computational witness. It refutes nothing until the kernel accepts
    /// `certificate`.
    Witness {
        summary: String,
        json: Json,
        certificate: ProofRequest,
    },
    /// No counterexample in the searched space: evidence, never proof.
    Survived { summary: String, json: Json },
}

/// A fact usable as a hypothesis in a candidate's proof context.
///
/// * Library facts name an audited theorem of the trusted Lean library.
/// * Discovered facts are previously verified conjectures. Their generated
///   proofs live in files that are not imported, so they are **inlined** as
///   `have Lk : <statement> := by <script>` and re-checked by the kernel inside
///   every proof that uses them. No trust is added by reusing them.
#[derive(Clone, Debug)]
pub struct Fact {
    pub node_id: String,
    pub proof_name: String,
    pub args: String,
    /// `(statement, script)` for an inlined, re-verified discovered lemma.
    pub inline: Option<(String, String)>,
}

impl Fact {
    pub fn library(node_id: &str, proof_name: &str, args: &str) -> Fact {
        Fact {
            node_id: node_id.into(),
            proof_name: proof_name.into(),
            args: args.into(),
            inline: None,
        }
    }

    pub fn discovered(node_id: &str, statement: &str, script: &str, args: &str) -> Fact {
        Fact {
            node_id: node_id.into(),
            proof_name: String::new(),
            args: args.into(),
            inline: Some((statement.into(), script.into())),
        }
    }
}

/// `intro`, the given facts as hypotheses, then `omega`. Inlined lemmas are
/// declared before the binders are introduced.
pub fn fact_script(intro: &str, facts: &[Fact]) -> String {
    let mut lines = Vec::new();
    for (i, f) in facts.iter().enumerate() {
        if let Some((statement, script)) = &f.inline {
            lines.push(format!("have L{i} : {statement} := by"));
            for l in script.lines() {
                lines.push(format!("  {l}"));
            }
        }
    }
    lines.push(intro.to_string());
    for (i, f) in facts.iter().enumerate() {
        let head = if f.inline.is_some() {
            format!("L{i}")
        } else {
            f.proof_name.clone()
        };
        lines.push(format!("have f{i} := {head} {}", f.args));
    }
    lines.push("omega".to_string());
    lines.join("\n")
}

/// A conjecture from some domain, driven through the shared research loop.
pub trait Candidate {
    fn id(&self) -> String;
    fn english(&self) -> String;
    fn lean_statement(&self) -> String;
    fn domain(&self) -> Domain;
    fn generator(&self) -> &'static str;
    fn rationale(&self) -> String;
    fn to_json(&self) -> Json;
    /// `(definition node id, substring of the Lean statement that uses it)`.
    fn definitions(&self) -> Vec<(&'static str, &'static str)> {
        Vec::new()
    }
    /// Domain-specific falsification, reproducible from `seed`.
    fn falsify(&self, seed: u64) -> Falsification;
    /// Tactic line introducing the binders, e.g. `intro n`.
    fn intro(&self) -> &'static str;
    /// Prefix shared by statements whose proofs may be reused as facts.
    fn fact_prefix(&self) -> &'static str;
    /// Arguments instantiating a reusable fact in this proof context.
    fn fact_args(&self) -> &'static str;
    /// Domains whose verified results may be offered as facts.
    fn fact_domains(&self) -> Vec<Domain> {
        vec![self.domain()]
    }
    /// Graph nodes a refutation certificate relies on (recorded as DependsOn).
    fn certificate_dependencies(&self) -> Vec<&'static str> {
        Vec::new()
    }
    /// Strategies derived from this candidate's shape (name, script).
    fn structural_strategies(&self) -> Vec<(String, String)> {
        Vec::new()
    }
}

/// Generic portfolio: bare `omega`, shape-derived strategies, each fact
/// alone, then all facts together. Each entry lists the facts it uses.
pub fn strategies(c: &dyn Candidate, facts: &[Fact]) -> Vec<(String, String, Vec<String>)> {
    let mut out = vec![("omega".to_string(), fact_script(c.intro(), &[]), Vec::new())];
    for (name, script) in c.structural_strategies() {
        out.push((name, script, Vec::new()));
    }
    for f in facts {
        out.push((
            format!("fact_omega[{}]", f.node_id),
            fact_script(c.intro(), std::slice::from_ref(f)),
            vec![f.node_id.clone()],
        ));
    }
    if facts.len() > 1 {
        out.push((
            "all_facts_omega".to_string(),
            fact_script(c.intro(), facts),
            facts.iter().map(|f| f.node_id.clone()).collect(),
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inlined_facts_are_declared_before_use() {
        let lib = Fact::library("thm:handshake", "Athanor.Graph.handshake", "g n hg");
        let found = Fact::discovered("conj:x", "∀ n : Nat, P n", "intro n\nomega", "n");
        let s = fact_script("intro n", &[lib, found]);
        let lines: Vec<&str> = s.lines().collect();
        assert_eq!(lines[0], "have L1 : ∀ n : Nat, P n := by");
        assert_eq!(lines[1], "  intro n");
        assert!(s.contains("have f0 := Athanor.Graph.handshake g n hg"));
        assert!(s.contains("have f1 := L1 n"));
        assert!(s.ends_with("omega"));
    }
}
