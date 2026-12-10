//! JANUS — controlled self-evaluation.
//!
//! JANUS does not modify the trusted core. It aggregates proof-search records,
//! ranks strategies by observed success and cost, classifies failures, and
//! compares a new run against the previous benchmark to detect regressions.
//! Any change to the search portfolio remains a source change that must pass
//! review, compilation, tests and benchmarks before it is trusted.

use crate::archimedes::ProofSearch;
use crate::json::Json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

#[derive(Clone, Debug, Default)]
pub struct StrategyStat {
    pub attempts: u32,
    pub successes: u32,
    pub total_ms: u128,
    pub failure_kinds: BTreeMap<String, u32>,
}

impl StrategyStat {
    pub fn mean_ms(&self) -> u128 {
        if self.attempts == 0 {
            0
        } else {
            self.total_ms / self.attempts as u128
        }
    }

    pub fn success_rate(&self) -> f64 {
        if self.attempts == 0 {
            0.0
        } else {
            self.successes as f64 / self.attempts as f64
        }
    }

    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("attempts", Json::int(self.attempts as i128))
            .with("successes", Json::int(self.successes as i128))
            .with("mean_ms", Json::int(self.mean_ms() as i128))
            .with(
                "success_rate_permille",
                Json::int((self.success_rate() * 1000.0).round() as i128),
            )
            .with(
                "failure_kinds",
                Json::Obj(
                    self.failure_kinds
                        .iter()
                        .map(|(k, v)| (k.clone(), Json::int(*v as i128)))
                        .collect(),
                ),
            )
    }
}

/// Classify a rejection reason into a stable bucket.
pub fn failure_kind(reason: &str) -> &'static str {
    let r = reason.to_lowercase();
    if r.contains("banned token") {
        "policy_violation"
    } else if r.contains("timed out") {
        "timeout"
    } else if r.contains("untrusted axioms") {
        "untrusted_axioms"
    } else if r.contains("axiom report missing") {
        "missing_axiom_report"
    } else if r.contains("verifier error") {
        "infrastructure"
    } else if r.contains("rejected") {
        "kernel_rejected"
    } else {
        "other"
    }
}

/// Key for shape-specific observations.
pub fn stat_key(shape: &str, strategy: &str) -> String {
    format!("{shape}/{strategy}")
}

pub fn collect(searches: &[ProofSearch]) -> BTreeMap<String, StrategyStat> {
    let mut stats: BTreeMap<String, StrategyStat> = BTreeMap::new();
    for search in searches {
        for attempt in &search.attempts {
            for key in [
                attempt.strategy.clone(),
                stat_key(search.goal_shape, &attempt.strategy),
            ] {
                let entry = stats.entry(key).or_default();
                entry.attempts += 1;
                entry.total_ms += attempt.duration_ms;
                if attempt.accepted {
                    entry.successes += 1;
                } else if let Some(reason) = &attempt.reason {
                    *entry
                        .failure_kinds
                        .entry(failure_kind(reason).to_string())
                        .or_insert(0) += 1;
                } else {
                    *entry.failure_kinds.entry("unknown".into()).or_insert(0) += 1;
                }
            }
        }
    }
    stats
}

/// Strategy order for a specific goal shape, falling back to the global order
/// when that shape has no observations yet.
pub fn recommended_order_for(stats: &BTreeMap<String, StrategyStat>, shape: &str) -> Vec<String> {
    let prefix = format!("{shape}/");
    let mut specific: BTreeMap<String, StrategyStat> = BTreeMap::new();
    for (key, value) in stats {
        if let Some(name) = key.strip_prefix(&prefix) {
            specific.insert(name.to_string(), value.clone());
        }
    }
    if specific.is_empty() {
        recommended_order(stats)
    } else {
        recommended_order(&specific)
    }
}

/// Ranking: success rate (desc), then mean cost (asc), then name.
pub fn recommended_order(stats: &BTreeMap<String, StrategyStat>) -> Vec<String> {
    let mut items: Vec<(&String, &StrategyStat)> = stats.iter().collect();
    items.sort_by(|a, b| {
        b.1.success_rate()
            .partial_cmp(&a.1.success_rate())
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.1.mean_ms().cmp(&b.1.mean_ms()))
            .then(a.0.cmp(b.0))
    });
    items.into_iter().map(|(k, _)| k.clone()).collect()
}

pub fn report(searches: &[ProofSearch]) -> Json {
    let stats = collect(searches);
    let mut shapes: BTreeSet<String> = BTreeSet::new();
    for key in stats.keys() {
        if let Some((shape, _)) = key.split_once('/') {
            shapes.insert(shape.to_string());
        }
    }
    let by_shape = shapes
        .iter()
        .map(|shape| {
            (
                shape.clone(),
                Json::arr(
                    recommended_order_for(&stats, shape)
                        .into_iter()
                        .map(Json::str),
                ),
            )
        })
        .collect();
    Json::obj()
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
            Json::arr(recommended_order(&stats).into_iter().map(Json::str)),
        )
        .with("recommended_by_shape", Json::Obj(by_shape))
        .with("searches", Json::int(searches.len() as i128))
}

/// Load persisted strategy statistics. Malformed files are ignored (an empty
/// prior is a safe prior; it can only change order, never verdicts).
pub fn load_stats(path: &Path) -> BTreeMap<String, StrategyStat> {
    let mut out: BTreeMap<String, StrategyStat> = BTreeMap::new();
    let Ok(text) = fs::read_to_string(path) else {
        return out;
    };
    let Ok(json) = Json::parse(&text) else {
        return out;
    };
    let Some(obj) = json.as_obj() else {
        return out;
    };
    for (name, value) in obj {
        let Some(stats) = value.as_obj() else {
            continue;
        };
        let attempts = stats
            .get("attempts")
            .and_then(|v| v.as_i128())
            .unwrap_or(0)
            .max(0) as u32;
        let successes = stats
            .get("successes")
            .and_then(|v| v.as_i128())
            .unwrap_or(0)
            .max(0) as u32;
        let total_ms = stats
            .get("total_ms")
            .and_then(|v| v.as_i128())
            .unwrap_or(0)
            .max(0) as u128;
        let mut failure_kinds = BTreeMap::new();
        if let Some(kinds) = stats.get("failure_kinds").and_then(|v| v.as_obj()) {
            for (k, v) in kinds {
                if let Some(n) = v.as_i128() {
                    failure_kinds.insert(k.clone(), n.max(0) as u32);
                }
            }
        }
        out.insert(
            name.clone(),
            StrategyStat {
                attempts,
                successes,
                total_ms,
                failure_kinds,
            },
        );
    }
    out
}

/// Persist strategy statistics as pretty JSON.
pub fn save_stats(path: &Path, stats: &BTreeMap<String, StrategyStat>) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let mut obj = Json::obj();
    for (name, stat) in stats {
        let failures = stat
            .failure_kinds
            .iter()
            .map(|(k, v)| (k.clone(), Json::int(*v as i128)))
            .collect();
        obj.insert(
            name.clone(),
            Json::obj()
                .with("attempts", Json::int(stat.attempts as i128))
                .with("successes", Json::int(stat.successes as i128))
                .with("total_ms", Json::int(stat.total_ms as i128))
                .with("failure_kinds", Json::Obj(failures)),
        );
    }
    fs::write(path, obj.to_pretty())
}

/// Add the observations of a run to a prior, returning the updated table.
pub fn merge_stats(base: &mut BTreeMap<String, StrategyStat>, searches: &[ProofSearch]) {
    for search in searches {
        for attempt in &search.attempts {
            for key in [
                attempt.strategy.clone(),
                stat_key(search.goal_shape, &attempt.strategy),
            ] {
                let entry = base.entry(key).or_default();
                entry.attempts = entry.attempts.saturating_add(1);
                entry.total_ms = entry.total_ms.saturating_add(attempt.duration_ms);
                if attempt.accepted {
                    entry.successes = entry.successes.saturating_add(1);
                } else if let Some(reason) = &attempt.reason {
                    let bucket = failure_kind(reason).to_string();
                    *entry.failure_kinds.entry(bucket).or_insert(0) += 1;
                }
            }
        }
    }
}

/// Compare aggregate metrics with a previous run. Returns human-readable
/// regression notices; an empty vector means no regression detected.
pub fn regressions(previous: Option<&Json>, current: &Json) -> Vec<String> {
    let mut out = Vec::new();
    let prev = match previous {
        Some(p) => p,
        None => return out,
    };
    let metrics = ["verified", "refuted", "counterexamples", "formalized"];
    let prev_metrics = prev.get("metrics");
    let cur_metrics = current.get("metrics");
    for key in metrics {
        let a = prev_metrics
            .and_then(|m| m.get(key))
            .and_then(|v| v.as_i128())
            .unwrap_or(0);
        let b = cur_metrics
            .and_then(|m| m.get(key))
            .and_then(|v| v.as_i128())
            .unwrap_or(0);
        if b < a {
            out.push(format!("regression: {key} dropped from {a} to {b}"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::archimedes::ProofAttempt;

    fn attempt(strategy: &str, accepted: bool, ms: u128, reason: Option<&str>) -> ProofAttempt {
        ProofAttempt {
            strategy: strategy.into(),
            accepted,
            duration_ms: ms,
            reason: reason.map(|r| r.to_string()),
            axioms: vec![],
            source_path: String::new(),
            script: String::new(),
        }
    }

    #[test]
    fn stats_and_ranking() {
        let searches = vec![
            ProofSearch {
                attempts: vec![
                    attempt("omega", true, 100, None),
                    attempt("simp", false, 50, Some("Lean rejected")),
                ],
                verified: true,
                winner: Some(0),
                total_ms: 150,
                minimized_script: None,
                used_lemmas: vec![],
                goal_shape: "universal_linear",
            },
            ProofSearch {
                attempts: vec![attempt("simp", false, 60, Some("Lean rejected"))],
                verified: false,
                winner: None,
                total_ms: 60,
                minimized_script: None,
                used_lemmas: vec![],
                goal_shape: "universal_linear",
            },
        ];
        let stats = collect(&searches);
        assert_eq!(stats["omega"].successes, 1);
        assert_eq!(stats["simp"].attempts, 2);
        assert_eq!(stats["simp"].failure_kinds["kernel_rejected"], 2);
        assert_eq!(recommended_order(&stats)[0], "omega");
        assert!(stats.contains_key("universal_linear/omega"));
        assert_eq!(
            recommended_order_for(&stats, "universal_linear")[0],
            "omega"
        );
    }

    #[test]
    fn merge_accumulates_observations() {
        let searches = vec![ProofSearch {
            attempts: vec![
                attempt("omega", true, 100, None),
                attempt("simp", false, 50, Some("Lean rejected")),
            ],
            verified: true,
            winner: Some(0),
            total_ms: 150,
            minimized_script: None,
            used_lemmas: vec![],
            goal_shape: "universal_linear",
        }];
        let mut stats = collect(&searches);
        let before = stats["omega"].attempts;
        merge_stats(&mut stats, &searches);
        assert_eq!(stats["omega"].attempts, before + 1);
        assert_eq!(stats["omega"].successes, 2);
        assert_eq!(stats["simp"].failure_kinds["kernel_rejected"], 2);
    }

    #[test]
    fn regression_detection() {
        let prev = Json::obj().with(
            "metrics",
            Json::obj()
                .with("verified", Json::int(5))
                .with("refuted", Json::int(2)),
        );
        let cur = Json::obj().with(
            "metrics",
            Json::obj()
                .with("verified", Json::int(4))
                .with("refuted", Json::int(2)),
        );
        let r = regressions(Some(&prev), &cur);
        assert_eq!(r.len(), 1);
        assert!(r[0].contains("verified"));
    }
}
