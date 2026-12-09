//! HERMES — research output.
//!
//! Reports are generated from the knowledge graph and the recorded artifacts;
//! they contain no unsupported prose. Every claim in a report points at a
//! node, an experiment record, a proof artifact or an explicit "unverified"
//! label.

use crate::json::Json;
use crate::model::Node;
use crate::store::Store;

fn meta_str<'a>(node: &'a Node, key: &str) -> Option<&'a str> {
    node.metadata.get(key).and_then(|v| v.as_str())
}

pub fn research_report(store: &Store, subjects: &[String], run_meta: &Json) -> String {
    let mut out = String::new();
    let run_id = run_meta
        .get("run_id")
        .and_then(|v| v.as_str())
        .unwrap_or("unknown");
    out.push_str(&format!("# ATHANOR research report — `{run_id}`\n\n"));
    out.push_str(
        "> **Trust statement.** Only statements whose status is `formally_verified` \
         have been accepted by the Lean kernel. `experimentally_supported` and \
         `inconclusive` results are not theorems. Bounded exhaustion is never a \
         proof of universal validity. This document is machine-generated and is \
         not a publication.\n\n",
    );
    out.push_str(&format!(
        "- Generated at: `{}`\n- Lean: `{}`\n- Orchestrator: `{}`\n\n",
        run_meta
            .get("generated_at")
            .and_then(|v| v.as_str())
            .unwrap_or("?"),
        run_meta
            .get("lean_version")
            .and_then(|v| v.as_str())
            .unwrap_or("?"),
        crate::VERSION
    ));

    out.push_str("## Summary\n\n| id | kind | status | statement |\n|---|---|---|---|\n");
    for id in subjects {
        if let Some(n) = store.node(id) {
            out.push_str(&format!(
                "| `{}` | {} | `{}` | {} |\n",
                n.id,
                n.kind.tag(),
                n.status.tag(),
                n.statement.replace('|', "\\|")
            ));
        }
    }
    out.push('\n');

    out.push_str("## Research subjects\n\n");
    for id in subjects {
        let node = match store.node(id) {
            Some(n) => n,
            None => continue,
        };
        out.push_str(&format!(
            "### {}\n\n`{}` — {} — status `{}`\n\n",
            node.title,
            node.id,
            node.kind.tag(),
            node.status.tag()
        ));
        out.push_str(&format!("**Statement.** {}\n\n", node.statement));
        if let Some(lean) = &node.lean_statement {
            out.push_str(&format!(
                "**Formal statement.**\n\n```lean\n{lean}\n```\n\n"
            ));
        }
        if let Some(rationale) = meta_str(node, "rationale") {
            out.push_str(&format!("**Rationale.** {rationale}\n\n"));
        }
        if let Some(generator) = meta_str(node, "generator") {
            out.push_str(&format!("**Generator.** `{generator}`\n\n"));
        }
        if let Some(check) = node.metadata.get("data_check") {
            let checked = check.get("checked").and_then(|v| v.as_i128()).unwrap_or(0);
            let failures = check
                .get("failures")
                .and_then(|v| v.as_arr())
                .map(|a| {
                    a.iter()
                        .filter_map(|x| x.as_i128().map(|n| n.to_string()))
                        .collect::<Vec<_>>()
                        .join(", ")
                })
                .unwrap_or_default();
            out.push_str(&format!(
                "**Computational data.** checked {checked} instances; failures: [{}]\n\n",
                if failures.is_empty() {
                    "none".to_string()
                } else {
                    failures
                }
            ));
        }
        if let Some(search) = node.metadata.get("search") {
            let outcome = search
                .get("outcome")
                .and_then(|v| v.as_str())
                .unwrap_or("?");
            let examined = search
                .get("examined")
                .and_then(|v| v.as_i128())
                .unwrap_or(0);
            let space = search.get("space").and_then(|v| v.as_str()).unwrap_or("?");
            out.push_str(&format!(
                "**ERIS search.** outcome `{outcome}`; examined {examined} instances in `{space}`.\n\n"
            ));
            if let Some(ce) = search.get("counterexample") {
                if let Some(witness) = ce.get("witness").and_then(|v| v.as_arr()) {
                    let ws = witness
                        .iter()
                        .filter_map(|x| x.as_i128().map(|n| n.to_string()))
                        .collect::<Vec<_>>()
                        .join(", ");
                    out.push_str(&format!("**Counterexample witness.** `({ws})`\n\n"));
                }
                if let Some(trace) = ce.get("trace").and_then(|v| v.as_arr()) {
                    for step in trace {
                        let label = step.get("label").and_then(|v| v.as_str()).unwrap_or("?");
                        let detail = step.get("detail").and_then(|v| v.as_str()).unwrap_or("?");
                        out.push_str(&format!("- _{label}_: `{detail}`\n"));
                    }
                    out.push('\n');
                }
            }
        }
        if let Some(proof) = node.metadata.get("proof_search") {
            let verified = proof
                .get("verified")
                .and_then(|v| v.as_bool())
                .unwrap_or(false);
            out.push_str(&format!(
                "**Proof search.** verified by portfolio: `{verified}`\n\n"
            ));
            if let Some(attempts) = proof.get("attempts").and_then(|v| v.as_arr()) {
                out.push_str("| strategy | accepted | ms | reason |\n|---|---|---|---|\n");
                for a in attempts {
                    out.push_str(&format!(
                        "| `{}` | {} | {} | {} |\n",
                        a.get("strategy").and_then(|v| v.as_str()).unwrap_or("?"),
                        a.get("accepted").and_then(|v| v.as_bool()).unwrap_or(false),
                        a.get("duration_ms").and_then(|v| v.as_i128()).unwrap_or(0),
                        a.get("reason")
                            .and_then(|v| v.as_str())
                            .unwrap_or("—")
                            .replace('|', "\\|")
                    ));
                }
                out.push('\n');
            }
            if let Some(script) = proof.get("minimized_script").and_then(|v| v.as_str()) {
                out.push_str(&format!("```lean\n{script}\n```\n\n"));
            }
        }
        let deps = store.transitive_dependencies(&node.id);
        if !deps.is_empty() {
            out.push_str("**Dependencies.**\n\n");
            for d in deps {
                out.push_str(&format!(
                    "- `{}` ({}, {}) — {}\n",
                    d.id,
                    d.kind.tag(),
                    d.status.tag(),
                    d.title
                ));
            }
            out.push('\n');
        }
        let dependents = store.dependents(&node.id);
        if !dependents.is_empty() {
            out.push_str("**Used by.**\n\n");
            for d in dependents {
                out.push_str(&format!("- `{}` ({})\n", d.id, d.status.tag()));
            }
            out.push('\n');
        }
        if !node.artifacts.is_empty() {
            out.push_str("**Artifacts.**\n\n");
            for a in &node.artifacts {
                out.push_str(&format!("- `{a}`\n"));
            }
            out.push('\n');
        }
        if let Some(axioms) = node.metadata.get("axioms").and_then(|v| v.as_arr()) {
            out.push_str(&format!(
                "**Axiom dependencies.** {}\n\n",
                axioms
                    .iter()
                    .filter_map(|x| x.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
    }

    out.push_str("## Negative and inconclusive results\n\n");
    let mut any_negative = false;
    for id in subjects {
        if let Some(n) = store.node(id) {
            if matches!(
                n.status,
                crate::model::Status::Inconclusive
                    | crate::model::Status::Refuted
                    | crate::model::Status::Open
            ) {
                any_negative = true;
                out.push_str(&format!(
                    "- `{}` — {} — {}\n",
                    n.id,
                    n.status.tag(),
                    n.title
                ));
            }
        }
    }
    if !any_negative {
        out.push_str("- none in this run\n");
    }
    out.push_str("\n## Limitations\n\n");
    out.push_str(
        "- The proof portfolio is a bounded tactic search; failure to find a proof is \
         recorded as `inconclusive`, never as falsity.\n\
         - Bounded counterexample searches establish only the absence of a witness in \
         the examined window.\n\
         - Novelty is not claimed: no literature review was performed by this run.\n\
         - Generated Lean sources are untrusted until accepted by the kernel; the \
         verifier records the exact source and the reported axioms.\n\n",
    );

    out.push_str("## Reproducibility\n\n```bash\n");
    out.push_str("# Rebuild the trusted core\nlake build\n\n");
    out.push_str(&format!(
        "# Re-run the research pipeline\ncargo run --release -- demo --dir {} --lean-root .\n",
        store.dir().display()
    ));
    out.push_str("```\n");
    out
}

pub fn research_report_json(store: &Store, subjects: &[String], run_meta: &Json) -> Json {
    let nodes: Vec<Json> = subjects
        .iter()
        .filter_map(|id| store.node(id))
        .map(|n| n.to_json())
        .collect();
    Json::obj()
        .with("run", run_meta.clone())
        .with("subjects", Json::arr(nodes))
        .with("graph_stats", store.stats())
        .with(
            "integrity_issues",
            Json::arr(store.integrity().into_iter().map(Json::str)),
        )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn report_contains_trust_statement() {
        let dir = std::env::temp_dir().join(format!(
            "athanor-hermes-{}-{}",
            std::process::id(),
            crate::store::now_utc().replace(':', "")
        ));
        let store = Store::open(&dir).unwrap();
        let report = research_report(&store, &[], &Json::obj().with("run_id", Json::str("t")));
        assert!(report.contains("Trust statement"));
        let _ = std::fs::remove_dir_all(dir);
    }
}
