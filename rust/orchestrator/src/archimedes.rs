//! ARCHIMEDES — automated proof laboratory (bounded tactic portfolio).
//!
//! The strategy space is explicit, generic and auditable: introduction,
//! linear arithmetic, definitional unfolding, algebraic normalisation, and
//! structural induction followed by normalisation. Strategies are *not*
//! keyed to specific theorem statements. A theorem is accepted only when the
//! Lean kernel accepts the generated script under the trust policy.
//!
//! Failure is a first-class outcome: every attempt is preserved with its
//! diagnostics so that JANUS can analyse which strategies fail and why.

use crate::conjecture::Conjecture;
use crate::formula::Formula;
use crate::janus::StrategyStat;
use crate::json::Json;
use crate::lean::{ProofRequest, VerificationReport, Verifier};
use std::collections::BTreeMap;
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct Strategy {
    pub name: &'static str,
    pub script: String,
}

/// A previously verified universal lemma that can be inlined into a proof.
#[derive(Clone, Debug)]
pub struct Lemma {
    pub id: String,
    pub statement: String,
    pub script: String,
    /// Structured body, when available, for structural applicability matching.
    pub body: Option<Formula>,
}

impl Lemma {
    /// Left-hand side of the outermost equation, with the binder stripped.
    pub fn lhs(&self) -> Option<String> {
        let left = self.statement.split(" = ").next()?;
        let lhs = left.rsplit(", ").next()?.trim();
        if lhs.is_empty() {
            None
        } else {
            Some(lhs.to_string())
        }
    }
}

/// Coarse goal shape used to prune strategies that cannot apply.
pub fn goal_shape(statement: &str) -> &'static str {
    let universal = statement.contains('∀');
    let existential = statement.contains('∃');
    let nonlinear = statement.contains('*') || statement.contains('^');
    if existential {
        "existential"
    } else if universal && nonlinear {
        "universal_nonlinear"
    } else if universal {
        "universal_linear"
    } else {
        "closed"
    }
}

#[derive(Clone, Debug)]
pub struct ProofAttempt {
    pub strategy: String,
    pub accepted: bool,
    pub duration_ms: u128,
    pub reason: Option<String>,
    pub axioms: Vec<String>,
    pub source_path: String,
    pub script: String,
}

impl ProofAttempt {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("strategy", Json::str(&self.strategy))
            .with("accepted", Json::bool(self.accepted))
            .with("duration_ms", Json::int(self.duration_ms as i128))
            .with(
                "reason",
                self.reason.as_ref().map(Json::str).unwrap_or(Json::Null),
            )
            .with("axioms", Json::arr(self.axioms.iter().map(Json::str)))
            .with("source_path", Json::str(&self.source_path))
            .with("script", Json::str(&self.script))
    }
}

#[derive(Clone, Debug)]
pub struct ProofSearch {
    pub attempts: Vec<ProofAttempt>,
    pub verified: bool,
    pub winner: Option<usize>,
    pub total_ms: u128,
    pub minimized_script: Option<String>,
    /// Lemma nodes inlined by the winning strategy (kernel re-checked).
    pub used_lemmas: Vec<String>,
    /// Coarse shape used to prune the portfolio.
    pub goal_shape: &'static str,
}

impl ProofSearch {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("verified", Json::bool(self.verified))
            .with(
                "winner_strategy",
                self.winner
                    .and_then(|i| self.attempts.get(i))
                    .map(|a| Json::str(&a.strategy))
                    .unwrap_or(Json::Null),
            )
            .with("total_ms", Json::int(self.total_ms as i128))
            .with(
                "attempts",
                Json::arr(self.attempts.iter().map(|a| a.to_json())),
            )
            .with(
                "minimized_script",
                self.minimized_script
                    .as_ref()
                    .map(Json::str)
                    .unwrap_or(Json::Null),
            )
            .with(
                "used_lemmas",
                Json::arr(self.used_lemmas.iter().map(Json::str)),
            )
            .with("goal_shape", Json::str(self.goal_shape))
    }
}

/// Extract the first binder name of a universally quantified statement.
fn first_binder(statement: &str) -> String {
    if let Some(pos) = statement.find('∀') {
        let rest = &statement[pos + '∀'.len_utf8()..];
        let name: String = rest
            .trim_start()
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '\'')
            .collect();
        if !name.is_empty() {
            return name;
        }
    }
    "n".into()
}

const NORMALIZE: &str =
    "simp only [Nat.mul_add, Nat.add_mul, Nat.mul_succ, Nat.mul_one, Nat.one_mul] at *";

/// The generic strategy portfolio, filtered by statement shape and ordered so
/// that generator hints are tried first.
pub fn strategies_for(statement: &str, hints: &[String]) -> Vec<Strategy> {
    let v = first_binder(statement);
    let universally_quantified = statement.contains('∀');
    let existential = statement.contains('∃');

    let mut all: Vec<Strategy> = Vec::new();
    if existential {
        for w in 0u32..3 {
            all.push(Strategy {
                name: match w {
                    0 => "exists_witness_0",
                    1 => "exists_witness_1",
                    _ => "exists_witness_2",
                },
                script: format!("refine ⟨{w}, ?_⟩\ndecide"),
            });
        }
    }
    all.push(Strategy {
        name: "decide",
        script: "decide".into(),
    });
    all.push(Strategy {
        name: "rfl",
        script: "rfl".into(),
    });
    if universally_quantified {
        all.push(Strategy {
            name: "omega",
            script: format!("intro {v}\nomega"),
        });
        all.push(Strategy {
            name: "simp",
            script: format!("intro {v}\nsimp"),
        });
        all.push(Strategy {
            name: "simp_omega",
            script: format!("intro {v}\n{NORMALIZE}\nomega"),
        });
        all.push(Strategy {
            name: "ring_norm_omega_all",
            script: "intros
simp only [Nat.mul_add, Nat.add_mul, Nat.mul_succ, Nat.mul_one,
           Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
           Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at *
omega"
                .into(),
        });
        all.push(Strategy {
            name: "ring_norm_omega",
            script: format!(
                "intro {v}\nsimp only [Nat.mul_add, Nat.add_mul, Nat.mul_succ, Nat.mul_one,\n\
                 Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at *\nomega"
            ),
        });
        all.push(Strategy {
            name: "induction_simp_omega",
            script: format!(
                "intro {v}\n\
                 induction {v} with\n\
                 | zero => simp\n\
                 | succ k ih =>\n\
                 \x20 simp [List.range_succ, List.sum_append, Nat.mul_add, Nat.add_mul,\n\
                 \x20       Nat.mul_succ, Nat.one_mul] at *\n\
                 \x20 omega"
            ),
        });
        all.push(Strategy {
            name: "induction_simp_all_omega",
            script: format!(
                "intro {v}\n\
                 induction {v} with\n\
                 | zero => decide\n\
                 | succ k ih =>\n\
                 \x20 simp_all only [Nat.mul_add, Nat.add_mul, Nat.mul_succ, Nat.one_mul,\n\
                 \x20       Nat.mul_one]\n\
                 \x20 omega"
            ),
        });
    }

    // Shape-based pruning: tactics that cannot apply are not attempted, which
    // saves a kernel invocation each and keeps JANUS statistics meaningful.
    match goal_shape(statement) {
        "closed" => all.retain(|st| matches!(st.name, "decide" | "rfl" | "simp")),
        "existential" => all.retain(|st| {
            st.name.starts_with("exists_witness") || matches!(st.name, "decide" | "simp" | "rfl")
        }),
        _ => all.retain(|st| !matches!(st.name, "decide" | "rfl")),
    }

    // Stable sort: hinted strategies first (in hint order), then the rest.
    let mut ordered = Vec::new();
    for hint in hints {
        if let Some(pos) = all.iter().position(|s| s.name == hint.as_str()) {
            ordered.push(all.remove(pos));
        }
    }
    ordered.extend(all);
    ordered
}

/// Collect the distinct exponents `k ≥ 2` of powers `x_0 ^ k` in a term.
fn var0_powers(t: &crate::formula::Term, out: &mut Vec<u32>) {
    use crate::formula::Term;
    match t {
        Term::Pow(base, k) => {
            if matches!(**base, Term::Var(0)) && *k >= 2 && !out.contains(k) {
                out.push(*k);
            }
            var0_powers(base, out);
        }
        Term::Add(a, b) | Term::Mul(a, b) | Term::Mod(a, b) | Term::Div(a, b) | Term::Sub(a, b) => {
            var0_powers(a, out);
            var0_powers(b, out);
        }
        Term::Var(_) | Term::Lit(_) => {}
    }
}

/// Residue-class strategy for `∀ v, m ∣ e(v)` with a small literal modulus.
///
/// Reduces divisibility to `e(v) % m = 0`, rewrites every power `v ^ k` with
/// `Nat.pow_mod`, records `v ≤ v ^ k` (so truncated subtraction stays linear
/// over the atoms `v ^ k`), splits on the `m` possible residues of `v` and
/// closes each case with `omega`. Derived from the formula's shape only.
pub fn residue_strategy(body: &Formula, v: &str) -> Option<Strategy> {
    let inner = match body {
        Formula::AllNat { x: 0, body } => body.as_ref(),
        other => other,
    };
    let Formula::Dvd(crate::formula::Term::Lit(m), e) = inner else {
        return None;
    };
    let m = *m;
    if !(2..=12).contains(&m) {
        return None;
    }
    let mut ks = Vec::new();
    var0_powers(e, &mut ks);
    ks.sort_unstable();
    let mut lines = vec![
        format!("intro {v}"),
        "apply Nat.dvd_of_mod_eq_zero".to_string(),
    ];
    for (i, k) in ks.iter().enumerate() {
        lines.push(format!(
            "have p{i} : {v} ^ {k} % {m} = ({v} % {m}) ^ {k} % {m} := Nat.pow_mod {v} {k} {m}"
        ));
        lines.push(format!("have l{i} : {v} ≤ {v} ^ {k} := by"));
        lines.push(format!("  cases {v} with"));
        lines.push("  | zero => simp".to_string());
        lines.push("  | succ _ => exact Nat.le_self_pow (by decide) _".to_string());
    }
    lines.push(format!(
        "have hr : {v} % {m} < {m} := Nat.mod_lt _ (by decide)"
    ));
    let pows: Vec<String> = (0..ks.len()).map(|i| format!("p{i}")).collect();
    lines.push(format!(
        "generalize hq : {v} % {m} = r at {} hr",
        pows.join(" ")
    ));
    let cases: Vec<String> = (0..m).map(|r| format!("r = {r}")).collect();
    lines.push(format!("have hc : {} := by omega", cases.join(" ∨ ")));
    let pats = vec!["rfl"; m as usize].join(" | ");
    if pows.is_empty() {
        lines.push(format!("rcases hc with {pats} <;> omega"));
    } else {
        lines.push(format!(
            "rcases hc with {pats} <;> simp at {} <;> omega",
            pows.join(" ")
        ));
    }
    Some(Strategy {
        name: "residue_cases_omega",
        script: lines.join("\n"),
    })
}

/// Induction that also splits the predecessor, for statements with truncated
/// subtraction `… - 1`: in the successor case a second `cases` turns
/// `(k + 1) - 1` into `k`, so the remaining goal is subtraction-free and the
/// normalised products are closed by `omega`.
pub fn induction_pred_strategy(statement: &str, v: &str) -> Option<Strategy> {
    if !statement.contains('∀') || !statement.contains("- 1") {
        return None;
    }
    let script = [
        format!("intro {v}"),
        format!("induction {v} with"),
        "| zero => simp".to_string(),
        "| succ k ih =>".to_string(),
        "  simp only [List.range_succ, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_sub_cancel] at *".to_string(),
        "  cases k with".to_string(),
        "  | zero => simp".to_string(),
        "  | succ m =>".to_string(),
        "    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *".to_string(),
        "    omega".to_string(),
    ]
    .join("\n");
    Some(Strategy {
        name: "induction_cases_pred",
        script,
    })
}

/// Order the portfolio using persisted JANUS measurements.
///
/// Hints from the generator remain first (they encode domain knowledge), then
/// strategies are ranked by empirical success rate and mean cost. Unknown
/// strategies keep their default relative order after the known ones. Ordering
/// can only change how quickly a verdict is reached, never the verdict itself:
/// every candidate is still compiled by the kernel.
pub fn strategies_for_with_prior(
    statement: &str,
    hints: &[String],
    prior: &BTreeMap<String, StrategyStat>,
    lemmas: &[Lemma],
    target_body: Option<&Formula>,
) -> Vec<Strategy> {
    let mut ordered = strategies_for(statement, hints);
    // Lemma-aware assembly: inline applicable verified universal lemmas as a
    // local `have` and rewrite with it. The inlined proof is recompiled as part
    // of the candidate, so this adds no trust surface.
    for lemma in lemmas {
        let applicable = match (&lemma.body, target_body) {
            (Some(lb), Some(tb)) => match lb.lhs_term() {
                Some(lhs) => tb.contains_term_instance(lhs),
                None => false,
            },
            _ => lemma
                .lhs()
                .map(|lhs| statement.contains(&lhs))
                .unwrap_or(false),
        };
        if !applicable || lemma.statement == statement {
            continue;
        }
        let indented = lemma
            .script
            .lines()
            .map(|l| format!("  {l}"))
            .collect::<Vec<_>>()
            .join(
                "
",
            );
        let script = format!(
            "intros
-- athanor-lemma:{}
have h_lemma : {} := by
{}
simp only [h_lemma, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at *
try omega",
            lemma.id, lemma.statement, indented
        );
        ordered.push(Strategy {
            name: "lemma_injection",
            script,
        });
    }
    // Build the hinted prefix in *hint order* (including lemma strategies).
    let mut head = Vec::new();
    for hint in hints {
        if let Some(pos) = ordered.iter().position(|s| s.name == hint.as_str()) {
            head.push(ordered.remove(pos));
        }
    }
    // Shape-derived strategies come right after the hints: they are built
    // from this statement's structure, so they must not be starved by the
    // attempt budget behind generic tactics with good global statistics.
    let v = first_binder(statement);
    let structural = [
        target_body.and_then(|b| residue_strategy(b, &v)),
        induction_pred_strategy(statement, &v),
    ];
    for st in structural.into_iter().flatten() {
        if !head.iter().any(|h: &Strategy| h.name == st.name) {
            head.push(st);
        }
    }
    let shape = goal_shape(statement);
    let stat = |name: &str| {
        prior
            .get(&crate::janus::stat_key(shape, name))
            .or_else(|| prior.get(name))
    };
    let mut rest = ordered;
    rest.sort_by(|a, b| {
        let sa = stat(a.name);
        let sb = stat(b.name);
        let rate = |s: Option<&StrategyStat>| s.map(|x| x.success_rate()).unwrap_or(-1.0);
        let cost = |s: Option<&StrategyStat>| s.map(|x| x.mean_ms()).unwrap_or(u128::MAX / 2);
        rate(sb)
            .partial_cmp(&rate(sa))
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(cost(sa).cmp(&cost(sb)))
            .then(a.name.cmp(b.name))
    });
    head.extend(rest);
    head
}

/// Run the portfolio until a strategy is accepted or the attempt budget is
/// exhausted.
pub fn search_statement(
    verifier: &Verifier,
    id: &str,
    statement: &str,
    hints: &[String],
    max_attempts: usize,
) -> ProofSearch {
    search_statement_with_prior(
        verifier,
        id,
        statement,
        hints,
        max_attempts,
        &BTreeMap::new(),
        &[],
        None,
    )
}

/// Same as [`search_statement`], with an explicit empirical prior.
// The entry point intentionally exposes every search input explicitly so that
// call sites record exactly what was searched with.
#[allow(clippy::too_many_arguments)]
pub fn search_statement_with_prior(
    verifier: &Verifier,
    id: &str,
    statement: &str,
    hints: &[String],
    max_attempts: usize,
    prior: &BTreeMap<String, StrategyStat>,
    lemmas: &[Lemma],
    target_body: Option<&Formula>,
) -> ProofSearch {
    let started = Instant::now();
    let shape = goal_shape(statement);
    let strategies = strategies_for_with_prior(statement, hints, prior, lemmas, target_body);
    let mut attempts = Vec::new();
    let mut winner = None;
    let mut used_lemmas: Vec<String> = Vec::new();
    for (i, strategy) in strategies.into_iter().take(max_attempts).enumerate() {
        let name = format!("athanor_probe_{}_{}", sanitize(id), i);
        let used_lemma = strategy
            .script
            .split("-- athanor-lemma:")
            .nth(1)
            .and_then(|rest| rest.split_whitespace().next())
            .map(|s| s.to_string());
        let req = ProofRequest {
            theorem_name: name,
            statement: statement.to_string(),
            script: strategy.script.clone(),
        };
        let report: VerificationReport = match verifier.verify(&req) {
            Ok(r) => r,
            Err(e) => {
                attempts.push(ProofAttempt {
                    strategy: strategy.name.to_string(),
                    accepted: false,
                    duration_ms: 0,
                    reason: Some(format!("verifier error: {e}")),
                    axioms: Vec::new(),
                    source_path: String::new(),
                    script: strategy.script,
                });
                continue;
            }
        };
        attempts.push(ProofAttempt {
            strategy: strategy.name.to_string(),
            accepted: report.accepted,
            duration_ms: report.duration_ms,
            reason: report.rejected_reason.clone(),
            axioms: report.axioms.clone(),
            source_path: report.source_path.clone(),
            script: strategy.script.clone(),
        });
        if report.accepted {
            winner = Some(attempts.len() - 1);
            used_lemmas.extend(used_lemma);
            break;
        }
    }
    let minimized_script = winner.map(|i| {
        minimize_script(
            verifier,
            statement,
            &attempts[i].script,
            &format!("athanor_min_{}", sanitize(id)),
        )
    });
    ProofSearch {
        attempts,
        verified: winner.is_some(),
        winner,
        total_ms: started.elapsed().as_millis(),
        minimized_script,
        used_lemmas,
        goal_shape: shape,
    }
}

/// Convenience wrapper for a full conjecture record.
pub fn search(verifier: &Verifier, conjecture: &Conjecture, max_attempts: usize) -> ProofSearch {
    search_statement(
        verifier,
        &conjecture.id,
        &conjecture.lean_statement,
        &conjecture.proof_hints,
        max_attempts,
    )
}

/// Greedy line-deletion minimisation: a line is removed if the kernel still
/// accepts the proof without it. Every candidate is re-verified; nothing is
/// assumed.
pub fn minimize_script(verifier: &Verifier, statement: &str, script: &str, name: &str) -> String {
    let mut lines: Vec<String> = script.lines().map(|s| s.to_string()).collect();
    let mut i = 0;
    let mut checks = 0;
    while i < lines.len() && checks < 6 {
        let mut candidate = lines.clone();
        candidate.remove(i);
        if candidate.is_empty() {
            break;
        }
        let req = ProofRequest {
            theorem_name: format!("{name}_{i}"),
            statement: statement.to_string(),
            script: candidate.join("\n"),
        };
        checks += 1;
        if let Ok(report) = verifier.verify(&req) {
            if report.accepted {
                lines = candidate;
                continue;
            }
        }
        i += 1;
    }
    lines.join("\n")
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
    fn hints_come_first_and_are_unique() {
        let s = strategies_for("∀ n : Nat, n = n", &["omega".into(), "decide".into()]);
        assert_eq!(s[0].name, "omega");
        // `decide` cannot prove a universal Nat statement, so shape pruning
        // removes it even when a generator hints it.
        assert!(!s.iter().any(|x| x.name == "decide"));
        let names: Vec<_> = s.iter().map(|x| x.name).collect();
        let mut dedup = names.clone();
        dedup.dedup();
        assert_eq!(names, dedup);
    }

    #[test]
    fn existential_strategies_are_scoped() {
        let s = strategies_for("∃ n : Nat, n = 0", &[]);
        assert!(s.iter().any(|x| x.name == "exists_witness_0"));
        let t = strategies_for("∀ n : Nat, n = n", &[]);
        assert!(!t.iter().any(|x| x.name == "exists_witness_0"));
    }

    #[test]
    fn prior_reorders_unhinted_strategies() {
        let mut prior = BTreeMap::new();
        prior.insert(
            "simp".to_string(),
            StrategyStat {
                attempts: 10,
                successes: 10,
                total_ms: 10,
                failure_kinds: BTreeMap::new(),
            },
        );
        let ordered = strategies_for_with_prior("∀ n : Nat, n = n", &[], &prior, &[], None);
        let simp_pos = ordered.iter().position(|s| s.name == "simp").unwrap();
        let induction_pos = ordered
            .iter()
            .position(|s| s.name == "induction_simp_all_omega")
            .unwrap();
        assert!(
            simp_pos < induction_pos,
            "prior must promote successful strategies"
        );
    }

    #[test]
    fn hints_stay_ahead_of_prior() {
        let mut prior = BTreeMap::new();
        prior.insert("simm".to_string(), StrategyStat::default());
        let ordered = strategies_for_with_prior(
            "∀ n : Nat, n = n",
            &["induction_simp_omega".to_string()],
            &prior,
            &[],
            None,
        );
        assert_eq!(ordered[0].name, "induction_simp_omega");
    }

    #[test]
    fn shape_pruning_drops_decide_for_universals() {
        let ordered = strategies_for("∀ n : Nat, n + 0 = n", &[]);
        assert!(!ordered.iter().any(|s| s.name == "decide"));
        assert!(ordered.iter().any(|s| s.name == "omega"));
        let closed = strategies_for("1 + 1 = 2", &[]);
        assert!(closed.iter().any(|s| s.name == "decide"));
        assert!(!closed.iter().any(|s| s.name == "omega"));
    }

    #[test]
    fn lemma_injection_is_added_and_hinted_first() {
        let lemma = Lemma {
            id: "conj:l".into(),
            statement: "∀ n : Nat, (n + 1) * (n + 1) = n * n + 2 * n + 1".into(),
            script: "intro n
simp only [Nat.mul_add, Nat.add_mul] at *
omega"
                .into(),
            body: None,
        };
        let ordered = strategies_for_with_prior(
            "∀ n : Nat, (n + 1) * (n + 1) + 1 = n * n + 2 * n + 2",
            &["lemma_injection".to_string()],
            &BTreeMap::new(),
            &[lemma],
            None,
        );
        assert_eq!(ordered[0].name, "lemma_injection");
        assert!(ordered[0].script.contains("-- athanor-lemma:conj:l"));
    }

    #[test]
    fn structural_matching_ignores_binder_names() {
        use crate::formula::{add, eq, lit, mul, var};
        let lemma_body = eq(
            mul(add(var(0), lit(1)), add(var(0), lit(1))),
            add(add(mul(var(0), var(0)), mul(lit(2), var(0))), lit(1)),
        );
        let target_body = eq(
            add(mul(add(var(0), lit(1)), add(var(0), lit(1))), lit(1)),
            add(add(mul(var(0), var(0)), mul(lit(2), var(0))), lit(2)),
        );
        let lemma = Lemma {
            id: "conj:l".into(),
            statement: "∀ k : Nat, (k + 1) * (k + 1) = k * k + 2 * k + 1".into(),
            script: "intro k".into(),
            body: Some(lemma_body),
        };
        let ordered = strategies_for_with_prior(
            "∀ n : Nat, (n + 1) * (n + 1) + 1 = n * n + 2 * n + 2",
            &["lemma_injection".to_string()],
            &BTreeMap::new(),
            &[lemma],
            Some(&target_body),
        );
        assert_eq!(ordered[0].name, "lemma_injection");
    }

    #[test]
    fn residue_strategy_is_derived_from_the_formula_shape() {
        use crate::formula::{add, dvd, eq, lit, pow, sub, var};
        let body = dvd(lit(6), sub(pow(var(0), 3), var(0)));
        let st = residue_strategy(&body, "n").expect("applies");
        assert!(st.script.contains("Nat.pow_mod n 3 6"));
        assert!(st
            .script
            .contains("r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5"));
        assert!(st.script.contains("generalize hq : n % 6 = r at p0 hr"));
        // Other shapes and large moduli are not handled.
        assert!(residue_strategy(&eq(var(0), var(0)), "n").is_none());
        assert!(residue_strategy(&dvd(lit(97), add(var(0), lit(1))), "n").is_none());
        // Linear bodies get no power facts.
        let lin = residue_strategy(&dvd(lit(2), add(var(0), var(0))), "n").unwrap();
        assert!(!lin.script.contains("pow_mod"));
    }

    #[test]
    fn predecessor_induction_only_for_truncated_subtraction() {
        assert!(
            induction_pred_strategy("∀ n : Nat, 2 * (List.range n).sum = n * (n - 1)", "n")
                .is_some()
        );
        assert!(induction_pred_strategy("∀ n : Nat, n + 0 = n", "n").is_none());
        let ordered = strategies_for_with_prior(
            "∀ n : Nat, 2 * (List.range n).sum = n * (n - 1)",
            &[],
            &BTreeMap::new(),
            &[],
            None,
        );
        assert_eq!(ordered[0].name, "induction_cases_pred");
    }

    #[test]
    fn binder_extraction() {
        assert_eq!(first_binder("∀ k : Nat, k = k"), "k");
        assert_eq!(first_binder("True"), "n");
    }
}
