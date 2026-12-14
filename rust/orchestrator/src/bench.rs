//! BENCHMARK SYSTEM — the unknown frontier (M1 subset).
//!
//! A versioned suite of problems with *expected* outcome classes. The suite
//! measures formalisation, proof-search success, counterexample discovery and
//! cost. It deliberately contains negative and inconclusive cases so that the
//! system cannot inflate its score by only attempting easy truths.

use crate::archimedes;
use crate::eris::{Eris, SearchOutcome, SearchSpace};
use crate::formula::{add, all_nat, disj, dvd, eq, le, lit, modulo, mul, pow, sub, var, Formula};
use crate::json::Json;
use crate::lean::Verifier;
use crate::store::now_utc;
use std::fs;
use std::path::Path;
use std::time::Instant;

pub const SUITE_VERSION: &str = "2026.12-m1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expectation {
    /// The portfolio is expected to find a kernel-accepted proof.
    Provable,
    /// A counterexample exists in a small window.
    Refutable,
    /// Deliberately open-ended: proof, refutation or neither are all honest.
    Either,
}

impl Expectation {
    pub fn tag(self) -> &'static str {
        match self {
            Expectation::Provable => "provable",
            Expectation::Refutable => "refutable",
            Expectation::Either => "either",
        }
    }
}

pub struct BenchProblem {
    pub id: &'static str,
    pub title: &'static str,
    pub statement: &'static str,
    pub hints: &'static [&'static str],
    pub expectation: Expectation,
    pub body: Option<Formula>,
    pub window: u32,
}

fn square_expansion_body() -> Formula {
    eq(
        mul(add(var(0), lit(1)), add(var(0), lit(1))),
        add(add(mul(var(0), var(0)), mul(lit(2), var(0))), lit(1)),
    )
}

pub fn problems() -> Vec<BenchProblem> {
    vec![
        BenchProblem {
            id: "b-even",
            title: "2n = n + n",
            statement: "∀ n : Nat, 2 * n = n + n",
            hints: &["omega", "ring_norm_omega"],
            expectation: Expectation::Provable,
            body: Some(all_nat(0, eq(mul(lit(2), var(0)), add(var(0), var(0))))),
            window: 200,
        },
        BenchProblem {
            id: "b-square-expansion",
            title: "(n+1)² expansion",
            statement: "∀ n : Nat, (n + 1) * (n + 1) = n * n + 2 * n + 1",
            hints: &["simp_omega", "ring_norm_omega"],
            expectation: Expectation::Provable,
            body: Some(all_nat(0, square_expansion_body())),
            window: 100,
        },
        BenchProblem {
            id: "b-parity",
            title: "Every natural is even or odd",
            statement: "∀ n : Nat, n % 2 = 0 ∨ n % 2 = 1",
            hints: &["omega"],
            expectation: Expectation::Provable,
            body: Some(all_nat(
                0,
                disj(
                    eq(modulo(var(0), lit(2)), lit(0)),
                    eq(modulo(var(0), lit(2)), lit(1)),
                ),
            )),
            window: 200,
        },
        BenchProblem {
            id: "b-binomial-two-vars",
            title: "(a+b)² expansion",
            statement: "∀ a b : Nat, (a + b) * (a + b) = a * a + 2 * a * b + b * b",
            hints: &["ring_norm_omega_all"],
            expectation: Expectation::Provable,
            body: None,
            window: 0,
        },
        BenchProblem {
            id: "b-sum-closed",
            title: "Closed form for the sum of range n",
            statement: "∀ n : Nat, 2 * (List.range n).sum = n * (n - 1)",
            hints: &["induction_simp_omega"],
            expectation: Expectation::Either,
            body: None,
            window: 0,
        },
        BenchProblem {
            id: "b-sum-odds",
            title: "Sum of first n odds",
            statement: "∀ n : Nat, 2 * (List.range n).sum + n = n * n",
            hints: &["induction_simp_omega", "simp_omega"],
            expectation: Expectation::Provable,
            body: None,
            window: 0,
        },
        BenchProblem {
            id: "b-comm-add",
            title: "Commutativity of addition",
            statement: "∀ n m : Nat, n + m = m + n",
            hints: &["omega", "simp"],
            expectation: Expectation::Provable,
            body: None,
            window: 0,
        },
        BenchProblem {
            id: "b-euler-prime",
            title: "Euler polynomial primality",
            statement: "∀ n : Nat, Athanor.Logic.IsPrime (n * n + n + 41)",
            hints: &["decide"],
            expectation: Expectation::Refutable,
            body: Some(all_nat(
                0,
                Formula::Prime(add(add(mul(var(0), var(0)), var(0)), lit(41))),
            )),
            window: 80,
        },
        BenchProblem {
            id: "b-false-square",
            title: "n² = n + n",
            statement: "∀ n : Nat, n * n = n + n",
            hints: &["omega"],
            expectation: Expectation::Refutable,
            body: Some(all_nat(0, eq(mul(var(0), var(0)), add(var(0), var(0))))),
            window: 50,
        },
        BenchProblem {
            id: "b-div-six",
            title: "6 divides n³ − n",
            statement: "∀ n : Nat, (6 ∣ (n ^ 3 - n))",
            hints: &["induction_simp_omega", "induction_simp_all_omega"],
            expectation: Expectation::Either,
            body: Some(all_nat(0, dvd(lit(6), sub(pow(var(0), 3), var(0))))),
            window: 300,
        },
        BenchProblem {
            id: "b-square-dominates",
            title: "n ≤ n² + 1",
            statement: "∀ n : Nat, n ≤ n * n + 1",
            hints: &["induction_simp_omega", "simp_omega"],
            expectation: Expectation::Either,
            body: Some(all_nat(0, le(var(0), add(mul(var(0), var(0)), lit(1))))),
            window: 300,
        },
    ]
}

fn strip_universal(f: &Formula) -> &Formula {
    match f {
        Formula::AllNat { body, .. } => body,
        other => other,
    }
}

struct ProblemResult {
    id: &'static str,
    title: &'static str,
    expectation: Expectation,
    formalized: bool,
    counterexample_found: bool,
    certificate_accepted: bool,
    proof_verified: bool,
    attempts: usize,
    duration_ms: u128,
    outcome: &'static str,
    detail: String,
}

impl ProblemResult {
    fn to_json(&self) -> Json {
        Json::obj()
            .with("id", Json::str(self.id))
            .with("title", Json::str(self.title))
            .with("expectation", Json::str(self.expectation.tag()))
            .with("formalized", Json::bool(self.formalized))
            .with(
                "counterexample_found",
                Json::bool(self.counterexample_found),
            )
            .with(
                "certificate_accepted",
                Json::bool(self.certificate_accepted),
            )
            .with("proof_verified", Json::bool(self.proof_verified))
            .with("proof_attempts", Json::int(self.attempts as i128))
            .with("duration_ms", Json::int(self.duration_ms as i128))
            .with("outcome", Json::str(self.outcome))
            .with("detail", Json::str(&self.detail))
    }
}

pub fn run(verifier: &Verifier, out_dir: &Path) -> Result<Json, Box<dyn std::error::Error>> {
    fs::create_dir_all(out_dir)?;
    let started = Instant::now();
    let mut results = Vec::new();
    let mut searches = Vec::new();
    let stats_path = out_dir.join("strategy_stats.json");
    let mut prior = crate::janus::load_stats(&stats_path);

    for p in problems() {
        let timer = Instant::now();
        let formalization =
            verifier.check_prop(p.statement, &format!("bench_{}", p.id.replace('-', "_")))?;
        let mut counterexample_found = false;
        let mut certificate_accepted = false;
        let mut ce_detail = String::new();

        if let Some(body) = &p.body {
            if p.window > 0 {
                let inner = strip_universal(body);
                let outcome = Eris::exhaustive(inner, &SearchSpace::window(p.window), 3_000_000);
                if let SearchOutcome::Counterexample(ce) = outcome {
                    counterexample_found = true;
                    let req = Eris::certificate_request(
                        inner,
                        &ce,
                        &format!("bench_ce_{}", p.id.replace('-', "_")),
                    );
                    let report = verifier.verify(&req)?;
                    certificate_accepted = report.accepted;
                    ce_detail = format!(
                        "witness {:?}; certificate {}",
                        ce.env,
                        if report.accepted {
                            "accepted"
                        } else {
                            "rejected"
                        }
                    );
                }
            }
        }

        let hints: Vec<String> = p.hints.iter().map(|h| h.to_string()).collect();
        let proof = archimedes::search_statement_with_prior(
            verifier,
            p.id,
            p.statement,
            &hints,
            5,
            &prior,
            &[],
            p.body.as_ref(),
        );
        let proof_verified = proof.verified;
        let attempts = proof.attempts.len();
        let outcome = if proof_verified {
            "verified"
        } else if counterexample_found && certificate_accepted {
            "refuted"
        } else {
            "inconclusive"
        };
        let detail = if proof_verified {
            format!(
                "kernel accepted `{}`",
                proof
                    .winner
                    .and_then(|i| proof.attempts.get(i))
                    .map(|a| a.strategy.as_str())
                    .unwrap_or("?")
            )
        } else if counterexample_found {
            ce_detail
        } else {
            format!(
                "no proof in {attempts} attempts; no counterexample in window {}",
                p.window
            )
        };
        results.push(ProblemResult {
            id: p.id,
            title: p.title,
            expectation: p.expectation,
            formalized: formalization.accepted,
            counterexample_found,
            certificate_accepted,
            proof_verified,
            attempts,
            duration_ms: timer.elapsed().as_millis(),
            outcome,
            detail,
        });
        searches.push(proof);
    }

    let verified = results.iter().filter(|r| r.proof_verified).count() as i128;
    let refuted = results
        .iter()
        .filter(|r| !r.proof_verified && r.counterexample_found && r.certificate_accepted)
        .count() as i128;
    let counterexamples = results.iter().filter(|r| r.counterexample_found).count() as i128;
    let formalized = results.iter().filter(|r| r.formalized).count() as i128;
    let total_ms = started.elapsed().as_millis();

    let current = Json::obj()
        .with("suite_version", Json::str(SUITE_VERSION))
        .with("generated_at", Json::str(now_utc()))
        .with("lean_version", Json::str(verifier.toolchain.lean_version()))
        .with("policy_source", Json::str(&verifier.policy.source))
        .with(
            "metrics",
            Json::obj()
                .with("problems", Json::int(results.len() as i128))
                .with("formalized", Json::int(formalized))
                .with("verified", Json::int(verified))
                .with("refuted", Json::int(refuted))
                .with("counterexamples", Json::int(counterexamples))
                .with("total_ms", Json::int(total_ms as i128)),
        )
        .with("problems", Json::arr(results.iter().map(|r| r.to_json())))
        .with("janus", crate::janus::report(&searches));

    crate::janus::merge_stats(&mut prior, &searches);
    crate::janus::save_stats(&stats_path, &prior)?;

    let last_path = out_dir.join("last.json");
    let previous = fs::read_to_string(&last_path)
        .ok()
        .and_then(|t| Json::parse(&t).ok());
    let regressions = crate::janus::regressions(previous.as_ref(), &current);

    let stamp = now_utc().replace(':', "").replace('T', "-");
    let run_path = out_dir.join(format!("results-{stamp}.json"));
    fs::write(&run_path, current.to_pretty())?;
    fs::write(&last_path, current.to_pretty())?;

    Ok(current.with(
        "regressions",
        Json::arr(regressions.into_iter().map(Json::str)),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn suite_is_non_trivial() {
        let ps = problems();
        assert!(ps.len() >= 11);
        assert!(ps.iter().any(|p| p.expectation == Expectation::Refutable));
        assert!(ps.iter().any(|p| p.expectation == Expectation::Provable));
    }

    #[test]
    fn every_statement_is_formal() {
        for p in problems() {
            assert!(p.statement.contains("Nat") || p.statement.contains("List"));
        }
    }
}
