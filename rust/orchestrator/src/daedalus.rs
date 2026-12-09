//! DAEDALUS — computational experimentation.
//!
//! Experiments are deterministic functions of their parameters and seed. Each
//! run records the algorithm, parameters, environment, seed, wall time and
//! exact (integer) output. Floating point is deliberately absent from the M1
//! kernel of experiments: every quantity here is an exact integer or a ratio
//! of integers, so no numerical uncertainty is hidden.

use crate::json::Json;
use crate::store::now_utc;
use std::collections::BTreeMap;
use std::process::Command;
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct ExperimentSpec {
    pub id: String,
    pub title: String,
    pub algorithm: String,
    pub parameters: BTreeMap<String, Json>,
    pub seed: u64,
}

#[derive(Clone, Debug)]
pub struct ExperimentResult {
    pub spec: ExperimentSpec,
    pub started_at: String,
    pub duration_ms: u128,
    pub output: Json,
    pub env: Json,
    pub reproducible: bool,
}

impl ExperimentResult {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("id", Json::str(&self.spec.id))
            .with("title", Json::str(&self.spec.title))
            .with("algorithm", Json::str(&self.spec.algorithm))
            .with("parameters", Json::Obj(self.spec.parameters.clone()))
            .with("seed", Json::int(self.spec.seed as i128))
            .with("started_at", Json::str(&self.started_at))
            .with("duration_ms", Json::int(self.duration_ms as i128))
            .with("output", self.output.clone())
            .with("environment", self.env.clone())
            .with("reproducible", Json::bool(self.reproducible))
            .with(
                "reproducibility_note",
                Json::str(
                    "Deterministic given parameters and seed; exact integer arithmetic only.",
                ),
            )
    }
}

pub fn environment() -> Json {
    let rustc = Command::new("rustc")
        .arg("--version")
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|| "unknown".into());
    Json::obj()
        .with("os", Json::str(std::env::consts::OS))
        .with("arch", Json::str(std::env::consts::ARCH))
        .with("rustc", Json::str(rustc))
        .with("orchestrator_version", Json::str(crate::VERSION))
        .with(
            "cpu_threads",
            Json::int(
                std::thread::available_parallelism()
                    .map(|n| n.get() as i128)
                    .unwrap_or(0),
            ),
        )
}

fn run<F>(spec: ExperimentSpec, f: F) -> ExperimentResult
where
    F: FnOnce(&ExperimentSpec) -> Json,
{
    let started_at = now_utc();
    let timer = Instant::now();
    let output = f(&spec);
    ExperimentResult {
        spec,
        started_at,
        duration_ms: timer.elapsed().as_millis(),
        output,
        env: environment(),
        reproducible: true,
    }
}

/// Exact divisor sum (σ) by enumeration.
pub fn divisor_sum(n: u128) -> u128 {
    let mut acc = 0u128;
    let mut d = 1u128;
    while d <= n {
        if n % d == 0 {
            acc += d;
        }
        d += 1;
    }
    acc
}

/// Experiment 1 — partial sums of odd numbers.
pub fn sum_odds_table(max_n: u32) -> ExperimentResult {
    let mut params = BTreeMap::new();
    params.insert("max_n".to_string(), Json::int(max_n as i128));
    let spec = ExperimentSpec {
        id: "exp:sum-odds-table".into(),
        title: "Partial sums of odd numbers".into(),
        algorithm: "iterate S(n) = 2*sum(range n) + n for n <= max_n".into(),
        parameters: params,
        seed: 0,
    };
    run(spec, |s| {
        let max_n = s
            .parameters
            .get("max_n")
            .and_then(|v| v.as_i128())
            .unwrap_or(0) as u32;
        let mut rows = Vec::new();
        let mut sum: u128 = 0;
        for n in 0..=max_n {
            let lhs = 2 * sum + n as u128;
            rows.push(
                Json::obj()
                    .with("n", Json::int(n as i128))
                    .with("twice_sum_plus_n", Json::str(lhs.to_string()))
                    .with("n_squared", Json::str((n as u128 * n as u128).to_string())),
            );
            sum += n as u128;
        }
        Json::obj().with("rows", Json::arr(rows))
    })
}

/// Experiment 2 — parity of the divisor sum versus perfect squares.
pub fn sigma_parity_sweep(limit: u32) -> ExperimentResult {
    let mut params = BTreeMap::new();
    params.insert("limit".to_string(), Json::int(limit as i128));
    let spec = ExperimentSpec {
        id: "exp:sigma-parity".into(),
        title: "Parity of σ(n) against perfect squares".into(),
        algorithm: "enumerate σ(n) exactly; compare oddness with squareness".into(),
        parameters: params,
        seed: 0,
    };
    run(spec, |s| {
        let limit = s
            .parameters
            .get("limit")
            .and_then(|v| v.as_i128())
            .unwrap_or(0) as u32;
        let mut mismatches = Vec::new();
        let mut squares = 0u128;
        let mut odd_sigma = 0u128;
        for n in 1..=limit {
            let sigma = divisor_sum(n as u128);
            // Classical result: σ(n) is odd iff n is a square or twice a
            // square. (An earlier, wrong hypothesis — "iff square" — was
            // refuted by this very sweep: σ(2) = 3 is odd but 2 is not a
            // square. The experiment and its note were corrected.)
            let nn = n as u128;
            let is_square = (1..=n).any(|k| (k as u128) * (k as u128) == nn);
            let twice_square = nn % 2 == 0 && {
                let h = nn / 2;
                (1..=n).any(|k| (k as u128) * (k as u128) == h)
            };
            let expected_odd = is_square || twice_square;
            if is_square {
                squares += 1;
            }
            if sigma % 2 == 1 {
                odd_sigma += 1;
            }
            if (sigma % 2 == 1) != expected_odd {
                mismatches.push(Json::int(n as i128));
            }
        }
        Json::obj()
            .with("checked", Json::int(limit as i128))
            .with("odd_sigma_count", Json::int(odd_sigma as i128))
            .with("square_count", Json::int(squares as i128))
            .with("mismatches", Json::arr(mismatches))
    })
}

/// Experiment 3 — Collatz stopping times on a bounded window.
pub fn collatz_stopping(limit: u32) -> ExperimentResult {
    let mut params = BTreeMap::new();
    params.insert("limit".to_string(), Json::int(limit as i128));
    let spec = ExperimentSpec {
        id: "exp:collatz-stopping".into(),
        title: "Total stopping times of Collatz orbits".into(),
        algorithm: "exact iteration with a step cap; cap hits are recorded".into(),
        parameters: params,
        seed: 0,
    };
    run(spec, |s| {
        let limit = s
            .parameters
            .get("limit")
            .and_then(|v| v.as_i128())
            .unwrap_or(0) as u32;
        let mut max_steps = 0u128;
        let mut argmax = 0u128;
        let mut capped = Vec::new();
        for start in 1..=limit {
            let mut n = start as u128;
            let mut steps = 0u128;
            while n != 1 && steps < 1000 {
                n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
                steps += 1;
            }
            if steps >= 1000 {
                capped.push(Json::int(start as i128));
            }
            if steps > max_steps {
                max_steps = steps;
                argmax = start as u128;
            }
        }
        Json::obj()
            .with("checked", Json::int(limit as i128))
            .with("max_stopping_time", Json::int(max_steps as i128))
            .with("argmax", Json::int(argmax as i128))
            .with("capped", Json::arr(capped))
    })
}

/// Experiment 4 — the handshake lemma on deterministic pseudo-random graphs.
pub fn graph_handshake(graphs: u32, vertices: u32, seed: u64) -> ExperimentResult {
    let mut params = BTreeMap::new();
    params.insert("graphs".to_string(), Json::int(graphs as i128));
    params.insert("vertices".to_string(), Json::int(vertices as i128));
    params.insert("edge_probability_percent".to_string(), Json::int(30));
    let spec = ExperimentSpec {
        id: "exp:graph-handshake".into(),
        title: "Degree sums in pseudo-random graphs".into(),
        algorithm: "xorshift64* graph sampling; verify Σdeg = 2|E|".into(),
        parameters: params,
        seed,
    };
    run(spec, |s| {
        let graphs = s
            .parameters
            .get("graphs")
            .and_then(|v| v.as_i128())
            .unwrap_or(0) as u32;
        let vertices = s
            .parameters
            .get("vertices")
            .and_then(|v| v.as_i128())
            .unwrap_or(0) as u32;
        let mut state = s.seed | 1;
        let mut rows = Vec::new();
        let mut all_ok = true;
        for _ in 0..graphs {
            let mut edges = 0u128;
            let mut degrees = vec![0u128; vertices as usize];
            for i in 0..vertices {
                for j in (i + 1)..vertices {
                    state = xorshift64(state);
                    if state % 100 < 30 {
                        edges += 1;
                        degrees[i as usize] += 1;
                        degrees[j as usize] += 1;
                    }
                }
            }
            let degree_sum: u128 = degrees.iter().sum();
            let ok = degree_sum == 2 * edges;
            all_ok &= ok;
            rows.push(
                Json::obj()
                    .with("vertices", Json::int(vertices as i128))
                    .with("edges", Json::int(edges as i128))
                    .with("degree_sum", Json::int(degree_sum as i128))
                    .with("identity_holds", Json::bool(ok)),
            );
        }
        Json::obj()
            .with("graphs", Json::arr(rows))
            .with("all_identities_hold", Json::bool(all_ok))
    })
}

fn xorshift64(mut x: u64) -> u64 {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    x.wrapping_mul(0x2545_f491_4f6c_dd1d)
}

/// The standard M1 experiment suite.
pub fn suite() -> Vec<ExperimentResult> {
    vec![
        sum_odds_table(100),
        sigma_parity_sweep(500),
        collatz_stopping(20_000),
        graph_handshake(25, 12, 0xA7_11_23),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn divisor_sums_known_values() {
        assert_eq!(divisor_sum(1), 1);
        assert_eq!(divisor_sum(6), 12);
        assert_eq!(divisor_sum(28), 56);
    }

    #[test]
    fn sigma_parity_has_no_mismatch_on_small_window() {
        let r = sigma_parity_sweep(300);
        assert_eq!(
            r.output
                .get("mismatches")
                .and_then(|m| m.as_arr())
                .map(|a| a.len()),
            Some(0)
        );
    }

    #[test]
    fn handshake_identity_holds() {
        let r = graph_handshake(10, 10, 7);
        assert_eq!(
            r.output
                .get("all_identities_hold")
                .and_then(|b| b.as_bool()),
            Some(true)
        );
    }

    #[test]
    fn experiments_are_reproducible() {
        let a = collatz_stopping(500);
        let b = collatz_stopping(500);
        assert_eq!(a.output, b.output);
    }
}
