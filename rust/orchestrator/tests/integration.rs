//! Integration tests across the trust boundary.
//!
//! These tests require the Lean project to be built (`lake build`). They are
//! deliberately not silently skipped: if the kernel is unavailable, the
//! cross-checks fail loudly.

use athanor::eris::{Eris, SearchSpace};
use athanor::formula::{add, eq, mul, var};
use athanor::json::Json;
use athanor::lean::{ProofRequest, Toolchain, Verifier};
use athanor::model::{Edge, Kind, Node, Relation, Status};
use athanor::store::{now_utc, Store};
use std::process::Command;

fn project_root() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn verifier() -> Verifier {
    let root = project_root();
    let toolchain = Toolchain::detect(Some(&root)).expect("Lean toolchain");
    Verifier::new(toolchain, root.join("target").join("it-verification")).expect("verifier")
}

fn temp_dir(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "athanor-it-{tag}-{}-{}",
        std::process::id(),
        now_utc().replace(':', "")
    ));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

#[test]
fn transition_table_matches_the_lean_core_pair_by_pair() {
    let root = project_root();
    let cli = root
        .join(".lake")
        .join("build")
        .join("bin")
        .join(if cfg!(windows) {
            "athanor-cli.exe"
        } else {
            "athanor-cli"
        });
    assert!(
        cli.exists(),
        "missing {}; run `lake build` in the project root first",
        cli.display()
    );
    let out = Command::new(&cli)
        .arg("epistemic-table")
        .current_dir(&root)
        .output()
        .expect("run athanor-cli");
    assert!(out.status.success());
    let json = Json::parse(String::from_utf8_lossy(&out.stdout).trim()).expect("valid JSON");
    let statuses = json
        .get("statuses")
        .and_then(|v| v.as_arr())
        .expect("statuses");
    assert_eq!(statuses.len(), Status::ALL.len());
    let transitions = json
        .get("transitions")
        .and_then(|v| v.as_arr())
        .expect("transitions");
    assert_eq!(transitions.len(), Status::ALL.len() * Status::ALL.len());
    for t in transitions {
        let from = Status::parse(t.get("from").and_then(|v| v.as_str()).unwrap()).unwrap();
        let to = Status::parse(t.get("to").and_then(|v| v.as_str()).unwrap()).unwrap();
        let allowed = t.get("allowed").and_then(|v| v.as_bool()).unwrap();
        assert_eq!(
            allowed,
            from.can_transition(to),
            "transition table mismatch for {} -> {}",
            from.tag(),
            to.tag()
        );
    }
}

#[test]
fn graph_persists_and_enforces_the_epistemic_rules() {
    let dir = temp_dir("store");
    let now = now_utc();
    {
        let mut store = Store::open(&dir).unwrap();
        let mut axiom = Node::new(
            "ax:t",
            Kind::Axiom,
            "test axiom",
            "an assumption",
            "test",
            &now,
        )
        .with_status(Status::Formalized);
        axiom.revisions.push(athanor::model::Revision {
            at: now.clone(),
            from: None,
            to: Status::Formalized,
            note: "seed".into(),
            actor: "test".into(),
        });
        store.add_node(axiom).unwrap();

        store
            .add_node(
                Node::new("def:d", Kind::Definition, "def", "x is even", "test", &now)
                    .with_lean("Even"),
            )
            .unwrap();
        store
            .set_status("def:d", Status::Formalized, "definition formalised", "test")
            .unwrap();
        store
            .add_node(
                Node::new("thm:t", Kind::Theorem, "thm", "2 is even", "test", &now)
                    .with_status(Status::Proposed)
                    .with_lean("Even 2"),
            )
            .unwrap();
        store
            .add_edge(Edge::new("thm:t", "def:d", Relation::UsesDefinition))
            .unwrap();
        store
            .add_edge(Edge::new("thm:t", "ax:t", Relation::DependsOn))
            .unwrap();

        // Illegal: experimental support cannot jump to formal verification.
        let err = store
            .set_status("thm:t", Status::FormallyVerified, "cheat", "test")
            .unwrap_err();
        assert!(format!("{err}").contains("illegal"));
        store
            .set_status("thm:t", Status::Formalized, "formalised", "test")
            .unwrap();
        store
            .set_status("thm:t", Status::UnderInvestigation, "investigate", "test")
            .unwrap();
        store
            .set_status("thm:t", Status::ExperimentallySupported, "checked", "test")
            .unwrap();
        store
            .set_status("thm:t", Status::ProofAttempted, "attempt", "test")
            .unwrap();
        // Verification without a proof artifact must be refused.
        let err = store
            .set_status("thm:t", Status::FormallyVerified, "verified", "test")
            .unwrap_err();
        assert!(format!("{err}").contains("proof artifact"));
        store
            .node_mut("thm:t")
            .unwrap()
            .artifacts
            .push("test/proof.lean".into());
        store
            .set_status("thm:t", Status::FormallyVerified, "verified", "test")
            .unwrap();

        // Duplicate id and duplicate statement are rejected.
        let dup_id = Node::new("thm:t", Kind::Theorem, "dup", "other", "test", &now);
        assert!(store.add_node(dup_id).is_err());
        let dup_stmt = Node::new("thm:t2", Kind::Theorem, "dup", "2 IS even", "test", &now);
        assert!(store.add_node(dup_stmt).is_err());

        store.save().unwrap();
        assert!(store.integrity().is_empty(), "{:?}", store.integrity());
    }
    let reopened = Store::open(&dir).unwrap();
    assert_eq!(
        reopened.node("thm:t").unwrap().status,
        Status::FormallyVerified
    );
    assert_eq!(reopened.transitive_dependencies("thm:t").len(), 2);
    assert_eq!(reopened.dependents("def:d").len(), 1);
    let export = dir.join("export.json");
    reopened.export(&export).unwrap();
    let mut fresh = Store::open(temp_dir("store-import")).unwrap();
    fresh.import(&export).unwrap();
    assert_eq!(fresh.graph().nodes.len(), reopened.graph().nodes.len());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn lemmas_persist_across_store_reopen() {
    let dir = temp_dir("lemmas");
    let now = now_utc();
    {
        let mut store = Store::open(&dir).unwrap();
        let mut node = Node::new(
            "conj:persisted",
            Kind::Conjecture,
            "persisted lemma",
            "∀ n, n = n",
            "test",
            &now,
        )
        .with_lean("∀ n : Nat, n = n")
        .with_status(Status::FormallyVerified)
        .with_meta(
            "proof_search",
            Json::obj().with(
                "minimized_script",
                Json::str(
                    "intro n
rfl",
                ),
            ),
        );
        node.artifacts.push("test/proof.lean".into());
        node.revisions.push(athanor::model::Revision {
            at: now.clone(),
            from: None,
            to: Status::FormallyVerified,
            note: "verified in test".into(),
            actor: "test".into(),
        });
        store.add_node(node).unwrap();
        store.save().unwrap();
    }
    let reopened = Store::open(&dir).unwrap();
    let lemmas = athanor::pipeline::load_lemmas(&reopened);
    assert_eq!(lemmas.len(), 1);
    assert_eq!(lemmas[0].id, "conj:persisted");
    assert!(lemmas[0].script.contains("rfl"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn dependency_cycles_are_detected() {
    let dir = temp_dir("cycle");
    let now = now_utc();
    let mut store = Store::open(&dir).unwrap();
    for id in ["n:a", "n:b"] {
        store
            .add_node(Node::new(
                id,
                Kind::Lemma,
                id,
                format!("statement {id}"),
                "test",
                &now,
            ))
            .unwrap();
    }
    store
        .add_edge(Edge::new("n:a", "n:b", Relation::DependsOn))
        .unwrap();
    store
        .add_edge(Edge::new("n:b", "n:a", Relation::DependsOn))
        .unwrap();
    let issues = store.integrity();
    assert!(issues.iter().any(|i| i.contains("cycle")), "{issues:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn euler_counterexample_certificate_is_accepted_by_the_kernel() {
    let v = verifier();
    let body = athanor::formula::Formula::Prime(add(
        add(mul(var(0), var(0)), var(0)),
        athanor::formula::lit(41),
    ));
    let outcome = Eris::exhaustive(&body, &SearchSpace::window(60), 1_000);
    let ce = match outcome {
        athanor::eris::SearchOutcome::Counterexample(ce) => ce,
        other => panic!("expected a counterexample, got {other:?}"),
    };
    assert_eq!(ce.env, vec![40], "minimal failing n for n²+n+41");
    let req = Eris::certificate_request(&body, &ce, "it_euler_certificate");
    let report = v.verify(&req).expect("verify");
    assert!(
        report.accepted,
        "certificate rejected: {:?}\n{}",
        report.rejected_reason, report.diagnostics
    );
    assert!(report
        .axioms
        .iter()
        .all(|a| ["propext", "Quot.sound", "Classical.choice"].contains(&a.as_str())));
    assert!(report.diagnostics.contains("depends on axioms"));
}

#[test]
fn true_theorems_are_accepted_and_false_ones_are_not() {
    let v = verifier();
    let good = ProofRequest {
        theorem_name: "it_true_arith".into(),
        statement: "∀ n : Nat, 2 * n = n + n".into(),
        script: "intro n\nomega".into(),
    };
    let r = v.verify(&good).unwrap();
    assert!(r.accepted, "{:?}", r.rejected_reason);

    let bad = ProofRequest {
        theorem_name: "it_false_claim".into(),
        statement: "∀ n : Nat, n * n = n".into(),
        script: "intro n\nomega".into(),
    };
    let r2 = v.verify(&bad).unwrap();
    assert!(!r2.accepted);

    let sorry = ProofRequest {
        theorem_name: "it_sorry_claim".into(),
        statement: "∀ n : Nat, n = n".into(),
        script: "sorry".into(),
    };
    let r3 = v.verify(&sorry).unwrap();
    assert!(!r3.accepted);
    assert!(r3.rejected_reason.as_deref().unwrap().contains("banned"));
}

#[test]
fn evaluator_agrees_with_lean_on_concrete_instances() {
    let v = verifier();
    // Differential test: Rust evaluates each closed formula, then Lean's
    // kernel is asked to confirm the same value with `decide`.
    let cases: Vec<athanor::formula::Formula> = vec![
        athanor::formula::Formula::Prime(athanor::formula::lit(41)),
        athanor::formula::Formula::Prime(athanor::formula::lit(1681)),
        athanor::formula::Formula::Dvd(athanor::formula::lit(6), athanor::formula::lit(12)),
        athanor::formula::Formula::Dvd(athanor::formula::lit(6), athanor::formula::lit(13)),
        eq(
            athanor::formula::modulo(athanor::formula::lit(17), athanor::formula::lit(5)),
            athanor::formula::lit(2),
        ),
    ];
    for (i, f) in cases.iter().enumerate() {
        let expected = f.eval_b(&[]).expect("closed formula must evaluate");
        let req = ProofRequest {
            theorem_name: format!("it_eval_case_{i}"),
            statement: format!(
                "Athanor.Logic.evalB {} (fun _ => 0) = some {}",
                f.render_ast(),
                expected
            ),
            script: "decide".into(),
        };
        let report = v.verify(&req).unwrap();
        assert!(
            report.accepted,
            "Lean disagreed with Rust on case {i}: {:?}\n{}",
            report.rejected_reason, report.diagnostics
        );
    }
}

#[test]
fn foundation_audit_confirms_the_registry_and_detects_tampering() {
    let v = verifier();
    let stmt = "∀ (g : Athanor.Graph.EdgeList) (n : Nat), Athanor.Graph.WellFormed g n → Athanor.Graph.degreeSum g n = 2 * g.length";
    let classical: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .map(|s| s.to_string())
        .collect();

    let honest = v
        .audit_foundation("Athanor.Graph.handshake", stmt, &classical)
        .unwrap();
    assert!(honest.consistent(), "{}", honest.diagnostics);

    // A strengthened statement (3 * length) is not the type of the proof.
    let forged = stmt.replace("2 * g.length", "3 * g.length");
    let audit = v
        .audit_foundation("Athanor.Graph.handshake", &forged, &classical)
        .unwrap();
    assert!(!audit.statement_matches);
    assert!(!audit.consistent());

    // Under-reporting the axioms (hiding Classical.choice) is detected.
    let hidden: Vec<String> = vec!["propext".into(), "Quot.sound".into()];
    let audit = v
        .audit_foundation("Athanor.Graph.handshake", stmt, &hidden)
        .unwrap();
    assert!(audit.statement_matches);
    assert!(!audit.axioms_match);
    assert!(!audit.consistent());
}

#[test]
fn every_seeded_foundation_passes_the_kernel_audit() {
    let dir = temp_dir("audit");
    let mut store = Store::open(&dir).unwrap();
    athanor::pipeline::seed_foundations(&mut store).unwrap();
    let audits = athanor::pipeline::audit_foundations(&store, &verifier()).unwrap();
    assert!(audits.len() >= 9);
    for (id, audit) in &audits {
        assert!(audit.consistent(), "{id}: {}", audit.diagnostics);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn graph_certificates_and_fact_proofs_pass_the_kernel() {
    use athanor::graphs::{self, GraphSearch, Invariant, Relation, Window};
    use athanor::research::{fact_script, Fact};
    let v = verifier();
    // A false bound learned from tiny graphs is refuted with a kernel certificate.
    let bad = Relation::Le(Invariant::Edges, Invariant::Vertices);
    let GraphSearch::Counterexample { witness, .. } =
        graphs::falsify(bad, Window::VALIDATION, 1, 0)
    else {
        panic!("expected a counterexample");
    };
    let cert = v
        .verify(&graphs::certificate(bad, &witness, "it_graph_refute"))
        .unwrap();
    assert!(
        cert.accepted,
        "{:?}\n{}",
        cert.rejected_reason, cert.diagnostics
    );

    // The handshake relation follows from the audited library fact.
    let hs = Relation::Double(Invariant::DegreeSum, Invariant::Edges);
    let fact = Fact::library("thm:handshake", "Athanor.Graph.handshake", "g n hg");
    let ok = v
        .verify(&athanor::lean::ProofRequest {
            theorem_name: "it_graph_handshake".into(),
            statement: hs.lean_statement(),
            script: fact_script("intro g n hg", &[fact]),
        })
        .unwrap();
    assert!(ok.accepted, "{:?}\n{}", ok.rejected_reason, ok.diagnostics);

    // Without the fact, bare omega cannot prove it: the fact is load-bearing.
    let bare = v
        .verify(&athanor::lean::ProofRequest {
            theorem_name: "it_graph_bare".into(),
            statement: hs.lean_statement(),
            script: fact_script("intro g n hg", &[]),
        })
        .unwrap();
    assert!(!bare.accepted);
}

#[test]
fn discovered_sequence_relation_is_proved_by_the_generic_induction() {
    use athanor::research::Candidate;
    use athanor::sequences;
    let v = verifier();
    let cands = sequences::generate();
    let geo = cands
        .iter()
        .find(|c| c.relation.math() == "Σ2ⁱ + 1 = 2ⁿ")
        .expect("geometric relation discovered from data");
    let report = v
        .verify(&athanor::lean::ProofRequest {
            theorem_name: "it_seq_geo".into(),
            statement: geo.lean_statement(),
            script: sequences::list_induction_script(),
        })
        .unwrap();
    assert!(
        report.accepted,
        "{:?}
{}",
        report.rejected_reason, report.diagnostics
    );
}
