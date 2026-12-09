//! ERIS — independent falsification laboratory.
//!
//! Searches a *bounded* space of instances for a violation of a formula. Every
//! negative outcome is reported as "no counterexample in this window", never
//! as a proof of validity. Witnesses are minimised and come with a full
//! evaluation trace, a reproducibility seed, and — when handed to the
//! pipeline — a kernel-checkable `evalB ... = some false` certificate.

use crate::formula::{render_env_fn, set_var, Env, Formula};
use crate::json::Json;

#[derive(Clone, Debug)]
pub struct SearchSpace {
    /// Inclusive lower bounds, one per variable.
    pub los: Vec<u32>,
    /// Window length per variable (domain is lo .. lo+count).
    pub counts: Vec<u32>,
    pub label: String,
}

impl SearchSpace {
    pub fn window(n: u32) -> SearchSpace {
        SearchSpace {
            los: vec![0],
            counts: vec![n],
            label: format!("0..{n}"),
        }
    }

    pub fn cardinality(&self) -> u128 {
        self.counts
            .iter()
            .fold(1u128, |acc, c| acc.saturating_mul(*c as u128))
    }
}

#[derive(Clone, Debug)]
pub struct TraceStep {
    pub label: String,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct Counterexample {
    pub env: Env,
    pub original: Env,
    pub trace: Vec<TraceStep>,
    pub seed: u64,
    pub discovered_by: String,
    pub shrink_steps: u32,
}

impl Counterexample {
    pub fn to_json(&self, formula: &Formula) -> Json {
        Json::obj()
            .with(
                "witness",
                Json::arr(self.env.iter().map(|v| Json::int(*v as i128))),
            )
            .with(
                "original_witness",
                Json::arr(self.original.iter().map(|v| Json::int(*v as i128))),
            )
            .with("seed", Json::int(self.seed as i128))
            .with("discovered_by", Json::str(&self.discovered_by))
            .with("shrink_steps", Json::int(self.shrink_steps as i128))
            .with("formula", formula.to_json())
            .with(
                "trace",
                Json::arr(self.trace.iter().map(|t| {
                    Json::obj()
                        .with("label", Json::str(&t.label))
                        .with("detail", Json::str(&t.detail))
                })),
            )
    }
}

#[derive(Clone, Debug)]
pub enum SearchOutcome {
    Counterexample(Counterexample),
    /// No violation in the examined window. Never a proof of validity.
    NoCounterexample {
        examined: u128,
        space: String,
        undecided_instances: u128,
    },
    /// The search could not run to completion.
    Undecided {
        reason: String,
    },
}

impl SearchOutcome {
    pub fn tag(&self) -> &'static str {
        match self {
            SearchOutcome::Counterexample(_) => "counterexample",
            SearchOutcome::NoCounterexample { .. } => "no_counterexample_in_window",
            SearchOutcome::Undecided { .. } => "undecided",
        }
    }

    pub fn to_json(&self, body: &Formula) -> Json {
        match self {
            SearchOutcome::Counterexample(ce) => Json::obj()
                .with("outcome", Json::str("counterexample"))
                .with("counterexample", ce.to_json(body)),
            SearchOutcome::NoCounterexample {
                examined,
                space,
                undecided_instances,
            } => Json::obj()
                .with("outcome", Json::str("no_counterexample_in_window"))
                .with("examined", Json::int(*examined as i128))
                .with("space", Json::str(space))
                .with(
                    "undecided_instances",
                    Json::int(*undecided_instances as i128),
                )
                .with(
                    "epistemic_note",
                    Json::str("bounded exhaustion is not a proof of universal validity"),
                ),
            SearchOutcome::Undecided { reason } => Json::obj()
                .with("outcome", Json::str("undecided"))
                .with("reason", Json::str(reason)),
        }
    }
}

pub struct Eris;

impl Eris {
    /// Exhaustive search over a Cartesian window. Refuses spaces larger than
    /// `limit` instances and reports that refusal honestly.
    #[allow(clippy::needless_range_loop)]
    pub fn exhaustive(body: &Formula, space: &SearchSpace, limit: u128) -> SearchOutcome {
        let total = space.cardinality();
        if total > limit {
            return SearchOutcome::Undecided {
                reason: format!(
                    "search space {} has {total} instances (limit {limit})",
                    space.label
                ),
            };
        }
        if space.los.len() != space.counts.len() {
            return SearchOutcome::Undecided {
                reason: "malformed search space".into(),
            };
        }
        let dims = space.los.len();
        let mut idx = vec![0u32; dims];
        let mut examined: u128 = 0;
        let mut undecided: u128 = 0;
        loop {
            let mut env = Env::new();
            for d in 0..dims {
                set_var(&mut env, d as u32, (space.los[d] + idx[d]) as u128);
            }
            match body.eval_b(&env) {
                Some(false) => {
                    let ce = shrink(body, &env, 0, "exhaustive");
                    return SearchOutcome::Counterexample(ce);
                }
                Some(true) => {}
                None => undecided += 1,
            }
            examined += 1;
            // Odometer increment.
            let mut carry = true;
            for d in (0..dims).rev() {
                if !carry {
                    break;
                }
                idx[d] += 1;
                if idx[d] < space.counts[d] {
                    carry = false;
                } else {
                    idx[d] = 0;
                }
            }
            if carry {
                break;
            }
        }
        SearchOutcome::NoCounterexample {
            examined,
            space: space.label.clone(),
            undecided_instances: undecided,
        }
    }

    /// Deterministic random sampling with a xorshift64* generator. The seed is
    /// recorded so the run can be replayed exactly.
    pub fn random(body: &Formula, space: &SearchSpace, seed: u64, samples: u64) -> SearchOutcome {
        if space.los.len() != space.counts.len() || space.counts.contains(&0) {
            return SearchOutcome::Undecided {
                reason: "malformed or empty search space".into(),
            };
        }
        let mut state = seed | 1;
        let mut examined: u128 = 0;
        let mut undecided: u128 = 0;
        for _ in 0..samples {
            let mut env = Env::new();
            for d in 0..space.los.len() {
                state = xorshift64(state);
                let offset = (state % space.counts[d] as u64) as u32;
                set_var(&mut env, d as u32, (space.los[d] + offset) as u128);
            }
            match body.eval_b(&env) {
                Some(false) => {
                    let ce = shrink(body, &env, seed, "random");
                    return SearchOutcome::Counterexample(ce);
                }
                Some(true) => {}
                None => undecided += 1,
            }
            examined += 1;
        }
        SearchOutcome::NoCounterexample {
            examined,
            space: format!("{} (random, seed {seed})", space.label),
            undecided_instances: undecided,
        }
    }

    /// Build a proof request whose subject is the *concrete failure* of the
    /// evaluator on the witness: `evalB body env = some false`. Acceptance of
    /// this request by the kernel, together with the verified theorem
    /// `evalB_correct`, turns the computational counterexample into a
    /// mathematical one.
    pub fn certificate_request(
        body: &Formula,
        ce: &Counterexample,
        name: &str,
    ) -> crate::lean::ProofRequest {
        let statement = format!(
            "Athanor.Logic.evalB {} {} = some false",
            body.render_ast(),
            render_env_fn(&ce.env)
        );
        crate::lean::ProofRequest {
            theorem_name: name.to_string(),
            statement,
            script: "decide".to_string(),
        }
    }

    /// Human-readable trace of the evaluation at the witness.
    pub fn explain(body: &Formula, env: &Env) -> Vec<TraceStep> {
        let mut steps = vec![TraceStep {
            label: "environment".into(),
            detail: env
                .iter()
                .enumerate()
                .map(|(i, v)| format!("v{i} = {v}"))
                .collect::<Vec<_>>()
                .join(", "),
        }];
        steps.push(TraceStep {
            label: "evaluation".into(),
            detail: match body.eval_b(env) {
                Some(true) => "evaluates to true".into(),
                Some(false) => "evaluates to false".into(),
                None => "evaluator could not decide this instance".into(),
            },
        });
        steps.push(TraceStep {
            label: "formula".into(),
            detail: body.render_lean(&["n", "m", "k"]),
        });
        steps
    }
}

fn shrink(body: &Formula, env: &Env, seed: u64, how: &str) -> Counterexample {
    let original = env.clone();
    let mut current = env.clone();
    let mut steps = 0u32;
    // Coordinate descent: halve each coordinate while the violation persists.
    for d in 0..current.len() {
        let mut candidate = current.clone();
        while candidate[d] > 0 {
            let next = candidate[d] / 2;
            let mut trial = candidate.clone();
            trial[d] = next;
            if body.eval_b(&trial) == Some(false) {
                candidate = trial;
                steps += 1;
            } else {
                break;
            }
        }
        // Try to zero the coordinate outright.
        let mut trial = candidate.clone();
        trial[d] = 0;
        if body.eval_b(&trial) == Some(false) {
            candidate = trial;
            steps += 1;
        }
        current = candidate;
    }
    let trace = Eris::explain(body, &current);
    Counterexample {
        env: current,
        original,
        trace,
        seed,
        discovered_by: how.to_string(),
        shrink_steps: steps,
    }
}

fn xorshift64(mut x: u64) -> u64 {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    x.wrapping_mul(0x2545_f491_4f6c_dd1d)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::{eq, mul, var};

    #[test]
    fn finds_and_shrinks_counterexample() {
        // `exhaustive` takes the *body*: the free variable is instantiated by
        // the search space, exactly as the pipeline does.
        let f = eq(mul(var(0), var(0)), var(0));
        let out = Eris::exhaustive(&f, &SearchSpace::window(100), 1_000_000);
        match out {
            SearchOutcome::Counterexample(ce) => {
                assert_eq!(ce.env[0], 2, "smallest square != itself is 2");
                assert_eq!(ce.original[0], 2);
            }
            other => panic!("expected counterexample, got {other:?}"),
        }
    }

    #[test]
    fn reports_window_exhaustion_honestly() {
        let f = eq(var(0), var(0));
        let out = Eris::exhaustive(&f, &SearchSpace::window(50), 1_000_000);
        match out {
            SearchOutcome::NoCounterexample { examined, .. } => assert_eq!(examined, 50),
            other => panic!("unexpected {other:?}"),
        }
    }

    #[test]
    fn random_is_reproducible() {
        let f = eq(var(0), var(0));
        let a = Eris::random(&f, &SearchSpace::window(1000), 42, 100);
        let b = Eris::random(&f, &SearchSpace::window(1000), 42, 100);
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
    }
}
