//! ATHANOR command line.

use athanor::json::Json;
use athanor::lean::{Toolchain, Verifier};
use athanor::model::Status;
use athanor::pipeline::{self, PipelineConfig};
use athanor::store::Store;
use std::path::PathBuf;

const USAGE: &str = "\
ATHANOR — autonomous scientific discovery engine (M1)

USAGE:
  athanor demo       [--dir DIR] [--artifacts DIR] [--lean-root DIR]
  athanor bench      [--out DIR] [--lean-root DIR]
  athanor status     [--dir DIR]
  athanor query <deps|dependents|def-users|lemmas|unresolved|contradictions|axioms> [ID] [--dir DIR]
  athanor integrity  [--dir DIR]
  athanor audit      [--dir DIR] [--artifacts DIR] [--lean-root DIR]
  athanor export <FILE> [--dir DIR]
  athanor import <FILE> [--dir DIR]
  athanor seed       [--dir DIR]
  athanor info       [--lean-root DIR]
  athanor janus      [--stats FILE]
  athanor prove \"∀ n : Nat, …\" [--hints a,b] [--max-attempts N]
                     [--dir DIR] [--lean-root DIR]

Defaults: --dir artifacts/knowledge, --artifacts artifacts, --out benchmarks.
The Lean project root is discovered by walking up from the current directory,
or supplied with --lean-root.
";

fn flag(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1))
        .cloned()
}

fn positional(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut skip = false;
    for a in args {
        if skip {
            skip = false;
            continue;
        }
        if a.starts_with("--") {
            skip = true;
            continue;
        }
        out.push(a.clone());
    }
    out
}

fn store_dir(args: &[String]) -> PathBuf {
    PathBuf::from(flag(args, "--dir").unwrap_or_else(|| "artifacts/knowledge".into()))
}

fn lean_root(args: &[String]) -> Option<PathBuf> {
    flag(args, "--lean-root").map(PathBuf::from)
}

fn printerr(msg: impl std::fmt::Display) {
    eprintln!("athanor: {msg}");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match args.first().map(|s| s.as_str()) {
        Some("demo") => cmd_demo(&args),
        Some("bench") => cmd_bench(&args),
        Some("status") => cmd_status(&args),
        Some("query") => cmd_query(&args),
        Some("integrity") => cmd_integrity(&args),
        Some("audit") => cmd_audit(&args),
        Some("export") => cmd_export(&args, true),
        Some("import") => cmd_export(&args, false),
        Some("seed") => cmd_seed(&args),
        Some("info") => cmd_info(&args),
        Some("janus") => cmd_janus(&args),
        Some("prove") => cmd_prove(&args),
        Some("help") | Some("--help") | Some("-h") | None => {
            println!("{USAGE}");
            0
        }
        Some(other) => {
            printerr(format!("unknown command `{other}`"));
            eprintln!("{USAGE}");
            2
        }
    };
    std::process::exit(code);
}

fn cmd_demo(args: &[String]) -> i32 {
    let config = PipelineConfig {
        store_dir: store_dir(args),
        artifact_dir: PathBuf::from(
            flag(args, "--artifacts").unwrap_or_else(|| "artifacts".into()),
        ),
        lean_root: lean_root(args),
        strategy_stats_path: PathBuf::from(
            flag(args, "--stats").unwrap_or_else(|| "benchmarks/strategy_stats.json".into()),
        ),
    };
    println!(
        "ATHANOR demo: store={} artifacts={}",
        config.store_dir.display(),
        config.artifact_dir.display()
    );
    match pipeline::run(&config) {
        Ok(summary) => {
            println!("run: {}", summary.run_id);
            println!("lean: {}", summary.lean_version);
            println!(
                "foundation audit: {} trusted-library theorems re-checked by the kernel",
                summary.foundations_audited
            );
            for r in &summary.results {
                println!("  [{}] {} — {}", r.outcome.tag(), r.id, r.detail);
            }
            let m = summary.metrics();
            println!(
                "metrics: verified={} refuted={} inconclusive={}",
                m.get("verified").and_then(|v| v.as_i128()).unwrap_or(0),
                m.get("refuted").and_then(|v| v.as_i128()).unwrap_or(0),
                m.get("inconclusive").and_then(|v| v.as_i128()).unwrap_or(0),
            );
            println!("report: {}", summary.report_markdown.display());
            if summary.integrity_issues.is_empty() {
                println!("integrity: OK");
            } else {
                println!("integrity: {} issue(s)", summary.integrity_issues.len());
                for issue in &summary.integrity_issues {
                    println!("  - {issue}");
                }
            }
            0
        }
        Err(e) => {
            printerr(format!("demo failed: {e}"));
            1
        }
    }
}

fn cmd_bench(args: &[String]) -> i32 {
    let out = PathBuf::from(flag(args, "--out").unwrap_or_else(|| "benchmarks".into()));
    let toolchain = match Toolchain::detect(lean_root(args).as_deref()) {
        Ok(t) => t,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let verifier = match Verifier::new(toolchain, out.join("verification")) {
        Ok(v) => v,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    match athanor::bench::run(&verifier, &out) {
        Ok(report) => {
            if let Some(metrics) = report.get("metrics") {
                println!("{}", metrics.to_pretty());
            }
            if let Some(regs) = report.get("regressions").and_then(|v| v.as_arr()) {
                if !regs.is_empty() {
                    println!("regressions detected:");
                    for r in regs {
                        if let Some(s) = r.as_str() {
                            println!("  - {s}");
                        }
                    }
                }
            }
            println!("suite written under {}", out.display());
            0
        }
        Err(e) => {
            printerr(format!("bench failed: {e}"));
            1
        }
    }
}

fn cmd_status(args: &[String]) -> i32 {
    match Store::open(store_dir(args)) {
        Ok(store) => {
            println!("{}", store.stats().to_pretty());
            0
        }
        Err(e) => {
            printerr(e);
            1
        }
    }
}

fn cmd_integrity(args: &[String]) -> i32 {
    match Store::open(store_dir(args)) {
        Ok(store) => {
            let issues = store.integrity();
            if issues.is_empty() {
                println!(
                    "integrity: OK ({} nodes, {} edges)",
                    store.graph().nodes.len(),
                    store.graph().edges.len()
                );
                0
            } else {
                println!("integrity: {} issue(s)", issues.len());
                for issue in issues {
                    println!("  - {issue}");
                }
                1
            }
        }
        Err(e) => {
            printerr(e);
            1
        }
    }
}

/// Re-check every seeded trusted-library theorem with the Lean kernel:
/// the registered statement must be the type of the named proof, and the
/// kernel's axiom report must equal the registered axioms.
fn cmd_audit(args: &[String]) -> i32 {
    let store = match Store::open(store_dir(args)) {
        Ok(s) => s,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let artifacts = PathBuf::from(flag(args, "--artifacts").unwrap_or_else(|| "artifacts".into()));
    let toolchain = match Toolchain::detect(lean_root(args).as_deref()) {
        Ok(t) => t,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let verifier = match Verifier::new(toolchain, artifacts.join("audit")) {
        Ok(v) => v,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let audits = match pipeline::audit_foundations(&store, &verifier) {
        Ok(a) => a,
        Err(e) => {
            printerr(format!("audit failed: {e}"));
            return 1;
        }
    };
    if audits.is_empty() {
        println!("audit: no trusted-library theorems registered (run `athanor seed`)");
        return 1;
    }
    let mut failures = 0;
    for (id, audit) in &audits {
        let verdict = if audit.consistent() {
            "consistent"
        } else {
            failures += 1;
            "INCONSISTENT"
        };
        println!(
            "  [{verdict}] {id} ({}) statement={} axioms={:?} recorded_match={} trusted={}",
            audit.proof_name,
            audit.statement_matches,
            audit.axioms,
            audit.axioms_match,
            audit.axioms_trusted
        );
        if !audit.consistent() && !audit.statement_matches {
            for line in audit.diagnostics.lines().take(6) {
                println!("      {line}");
            }
        }
    }
    let report = Json::obj()
        .with("checked", Json::int(audits.len() as i128))
        .with("inconsistent", Json::int(failures as i128))
        .with(
            "entries",
            Json::arr(
                audits
                    .iter()
                    .map(|(id, a)| a.to_json().with("id", Json::str(id))),
            ),
        );
    let path = artifacts.join("audit").join("foundation_audit.json");
    if let Err(e) = std::fs::write(&path, report.to_pretty()) {
        printerr(format!("cannot write {}: {e}", path.display()));
        return 1;
    }
    println!(
        "audit: {}/{} consistent; report {}",
        audits.len() - failures,
        audits.len(),
        path.display()
    );
    if failures == 0 {
        0
    } else {
        1
    }
}

fn node_json(n: &athanor::model::Node) -> Json {
    Json::obj()
        .with("id", Json::str(&n.id))
        .with("kind", Json::str(n.kind.tag()))
        .with("status", Json::str(n.status.tag()))
        .with("title", Json::str(&n.title))
        .with(
            "domain",
            n.domain.map(|d| Json::str(d.tag())).unwrap_or(Json::Null),
        )
}

fn cmd_query(args: &[String]) -> i32 {
    let pos = positional(args);
    let sub = pos.get(1).map(|s| s.as_str()).unwrap_or("");
    let id = pos.get(2).map(|s| s.as_str());
    let store = match Store::open(store_dir(args)) {
        Ok(s) => s,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let out = match sub {
        "deps" | "dependents" | "def-users" => {
            let id = match id {
                Some(i) => i,
                None => {
                    printerr("query requires an id");
                    return 2;
                }
            };
            if store.node(id).is_none() {
                printerr(format!("unknown node {id}"));
                return 1;
            }
            let nodes = match sub {
                "deps" => store.transitive_dependencies(id),
                "dependents" => store.dependents(id),
                _ => store.users_of_definition(id),
            };
            Json::arr(nodes.iter().map(|n| node_json(n)))
        }
        "node" => {
            let id = match id {
                Some(i) => i,
                None => {
                    printerr("query node requires an id");
                    return 2;
                }
            };
            match store.node(id) {
                Some(n) => n.to_json(),
                None => {
                    printerr(format!("unknown node {id}"));
                    return 1;
                }
            }
        }
        "related" => {
            let id = match id {
                Some(i) => i,
                None => {
                    printerr("query related requires an id");
                    return 2;
                }
            };
            if store.node(id).is_none() {
                printerr(format!("unknown node {id}"));
                return 1;
            }
            Json::arr(
                store
                    .graph()
                    .edges
                    .iter()
                    .filter(|e| e.from == id || e.to == id)
                    .map(|e| {
                        let other = if e.from == id { &e.to } else { &e.from };
                        Json::obj()
                            .with(
                                "direction",
                                Json::str(if e.from == id { "out" } else { "in" }),
                            )
                            .with("relation", Json::str(e.relation.tag()))
                            .with("note", Json::str(&e.note))
                            .with(
                                "node",
                                store.node(other).map(node_json).unwrap_or(Json::Null),
                            )
                    }),
            )
        }
        "lemmas" => {
            let lemmas = pipeline::load_lemmas(&store);
            Json::arr(lemmas.iter().map(|l| {
                Json::obj()
                    .with("id", Json::str(&l.id))
                    .with("statement", Json::str(&l.statement))
                    .with("script_lines", Json::int(l.script.lines().count() as i128))
                    .with("structured_body", Json::bool(l.body.is_some()))
            }))
        }
        "unresolved" => Json::arr(store.unresolved().iter().map(|n| node_json(n))),
        "contradictions" => Json::arr(
            store
                .contradictions()
                .iter()
                .map(|(a, b)| Json::obj().with("a", node_json(a)).with("b", node_json(b))),
        ),
        "axioms" => Json::arr(store.statements_with_axioms().iter().map(|(n, ax)| {
            Json::obj()
                .with("node", node_json(n))
                .with("axioms", Json::arr(ax.iter().map(Json::str)))
        })),
        other => {
            printerr(format!("unknown query `{other}`"));
            return 2;
        }
    };
    println!("{}", out.to_pretty());
    0
}

fn cmd_export(args: &[String], export: bool) -> i32 {
    let pos = positional(args);
    let path = match pos.get(1) {
        Some(p) => p.clone(),
        None => {
            printerr("export/import requires a file path");
            return 2;
        }
    };
    let mut store = match Store::open(store_dir(args)) {
        Ok(s) => s,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let result = if export {
        store.export(&path)
    } else {
        store.import(&path)
    };
    match result {
        Ok(()) => {
            println!("{}: {path}", if export { "exported" } else { "imported" });
            0
        }
        Err(e) => {
            printerr(e);
            1
        }
    }
}

fn cmd_seed(args: &[String]) -> i32 {
    match Store::open(store_dir(args)) {
        Ok(mut store) => match pipeline::seed_foundations(&mut store) {
            Ok(()) => {
                println!(
                    "seeded foundational knowledge ({} nodes)",
                    store.graph().nodes.len()
                );
                0
            }
            Err(e) => {
                printerr(e);
                1
            }
        },
        Err(e) => {
            printerr(e);
            1
        }
    }
}

fn cmd_janus(args: &[String]) -> i32 {
    let path = PathBuf::from(
        flag(args, "--stats").unwrap_or_else(|| "benchmarks/strategy_stats.json".into()),
    );
    let stats = athanor::janus::load_stats(&path);
    if stats.is_empty() {
        printerr(format!(
            "no strategy statistics at {}; run `athanor bench` first",
            path.display()
        ));
        return 1;
    }
    let order = athanor::janus::recommended_order(&stats);
    let mut shapes: Vec<String> = stats
        .keys()
        .filter_map(|k| k.split_once('/').map(|(shape, _)| shape.to_string()))
        .collect();
    shapes.sort();
    shapes.dedup();
    let by_shape: std::collections::BTreeMap<String, Json> = shapes
        .iter()
        .map(|shape| {
            (
                shape.clone(),
                Json::arr(
                    athanor::janus::recommended_order_for(&stats, shape)
                        .into_iter()
                        .map(Json::str),
                ),
            )
        })
        .collect();
    let out = Json::obj()
        .with(
            "strategy_stats",
            Json::Obj(
                stats
                    .iter()
                    .map(|(k, v)| (k.clone(), v.to_json()))
                    .collect(),
            ),
        )
        .with(
            "recommended_order",
            Json::arr(order.into_iter().map(Json::str)),
        )
        .with("recommended_by_shape", Json::Obj(by_shape));
    println!("{}", out.to_pretty());
    0
}

fn cmd_prove(args: &[String]) -> i32 {
    let pos = positional(args);
    let statement = match pos.get(1) {
        Some(s) => s.clone(),
        None => {
            printerr("prove requires a Lean statement, e.g. \"∀ n : Nat, 2 * n = n + n\"");
            return 2;
        }
    };
    let max_attempts = flag(args, "--max-attempts")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(6);
    let hints: Vec<String> = flag(args, "--hints")
        .map(|s| {
            s.split(',')
                .map(|x| x.trim().to_string())
                .filter(|x| !x.is_empty())
                .collect()
        })
        .unwrap_or_default();
    let toolchain = match Toolchain::detect(lean_root(args).as_deref()) {
        Ok(t) => t,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let artifact_dir =
        PathBuf::from(flag(args, "--artifacts").unwrap_or_else(|| "artifacts".into()));
    let verifier = match Verifier::new(toolchain, artifact_dir.join("verification")) {
        Ok(v) => v,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let store = match Store::open(store_dir(args)) {
        Ok(s) => s,
        Err(e) => {
            printerr(e);
            return 1;
        }
    };
    let lemmas = pipeline::load_lemmas(&store);
    let stats_path = PathBuf::from(
        flag(args, "--stats").unwrap_or_else(|| "benchmarks/strategy_stats.json".into()),
    );
    let prior = athanor::janus::load_stats(&stats_path);
    let result = athanor::archimedes::search_statement_with_prior(
        &verifier,
        "prove_cli",
        &statement,
        &hints,
        max_attempts,
        &prior,
        &lemmas,
        None,
    );
    let out = Json::obj()
        .with("statement", Json::str(&statement))
        .with("verified", Json::bool(result.verified))
        .with("goal_shape", Json::str(result.goal_shape))
        .with(
            "used_lemmas",
            Json::arr(result.used_lemmas.iter().map(Json::str)),
        )
        .with(
            "attempts",
            Json::arr(result.attempts.iter().map(|a| a.to_json())),
        )
        .with(
            "script",
            result
                .minimized_script
                .as_ref()
                .map(Json::str)
                .unwrap_or(Json::Null),
        )
        .with("available_lemmas", Json::int(lemmas.len() as i128));
    println!("{}", out.to_pretty());
    if result.verified {
        0
    } else {
        1
    }
}

fn cmd_info(args: &[String]) -> i32 {
    let mut info = Json::obj()
        .with("engine", Json::str("athanor"))
        .with("version", Json::str(athanor::VERSION))
        .with("target_os", Json::str(std::env::consts::OS))
        .with("target_arch", Json::str(std::env::consts::ARCH))
        .with("statuses", Json::int(Status::ALL.len() as i128));
    match Toolchain::detect(lean_root(args).as_deref()) {
        Ok(t) => {
            info.insert("lean", Json::str(t.lean_version()));
            info.insert("lean_root", Json::str(t.lean_root.display().to_string()));
        }
        Err(e) => {
            info.insert("lean", Json::str(format!("unavailable: {e}")));
        }
    }
    println!("{}", info.to_pretty());
    0
}
