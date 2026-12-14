//! Data-driven conjectures about integer sequences indexed by `n : Nat`.
//!
//! * Ten invariants (`Σi`, `Σi²`, `Σi³`, `Σ2ⁱ`, `2ⁿ`, `n⁴ … n`, `1`), each with
//!   an exact Rust evaluator and a Lean term.
//! * PROMETHEUS: integer relations `Σ cᵢ·Xᵢ(n) = 0` with coefficients in
//!   −6…6 over at most four invariants that vanish on every training point
//!   `n ≤ 5`. Only relations of minimal support are kept, normalised
//!   (gcd 1) and written without subtraction (`positive side = negative side`).
//! * ERIS: exhaustive exact check on `n ≤ 100`; a witness becomes a kernel
//!   certificate by instantiation and `decide`.
//! * ARCHIMEDES: a generic induction over `List.range` that unfolds one step
//!   of every sum and closes with `omega`, with the products as atoms.
//!
//! Nothing here encodes a particular identity: the relations come from data.

use crate::json::Json;
use crate::lean::ProofRequest;
use crate::model::Domain;
use crate::research::{Candidate, Falsification};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Seq {
    Tri,
    SumSq,
    SumCube,
    Geo,
    Pow2,
    N4,
    N3,
    N2,
    N,
    One,
}

impl Seq {
    pub const ALL: [Seq; 10] = [
        Seq::Tri,
        Seq::SumSq,
        Seq::SumCube,
        Seq::Geo,
        Seq::Pow2,
        Seq::N4,
        Seq::N3,
        Seq::N2,
        Seq::N,
        Seq::One,
    ];

    /// Exact value for `n ≤ 100` (fits comfortably in `i128`).
    pub fn eval(self, n: u32) -> i128 {
        let m = n as i128;
        match self {
            Seq::Tri => (0..m).sum(),
            Seq::SumSq => (0..m).map(|i| i * i).sum(),
            Seq::SumCube => (0..m).map(|i| i * i * i).sum(),
            Seq::Geo => (0..n).map(|i| 1i128 << i).sum(),
            Seq::Pow2 => 1i128 << n,
            Seq::N4 => m * m * m * m,
            Seq::N3 => m * m * m,
            Seq::N2 => m * m,
            Seq::N => m,
            Seq::One => 1,
        }
    }

    pub fn lean(self) -> &'static str {
        match self {
            Seq::Tri => "(List.range n).sum",
            Seq::SumSq => "((List.range n).map (fun i => i * i)).sum",
            Seq::SumCube => "((List.range n).map (fun i => i * i * i)).sum",
            Seq::Geo => "((List.range n).map (fun i => 2 ^ i)).sum",
            Seq::Pow2 => "2 ^ n",
            Seq::N4 => "n * n * n * n",
            Seq::N3 => "n * n * n",
            Seq::N2 => "n * n",
            Seq::N => "n",
            Seq::One => "1",
        }
    }

    pub fn tag(self) -> &'static str {
        match self {
            Seq::Tri => "sum",
            Seq::SumSq => "sumsq",
            Seq::SumCube => "sumcube",
            Seq::Geo => "geo",
            Seq::Pow2 => "pow2",
            Seq::N4 => "n4",
            Seq::N3 => "n3",
            Seq::N2 => "n2",
            Seq::N => "n",
            Seq::One => "one",
        }
    }

    pub fn math(self) -> &'static str {
        match self {
            Seq::Tri => "Σi",
            Seq::SumSq => "Σi²",
            Seq::SumCube => "Σi³",
            Seq::Geo => "Σ2ⁱ",
            Seq::Pow2 => "2ⁿ",
            Seq::N4 => "n⁴",
            Seq::N3 => "n³",
            Seq::N2 => "n²",
            Seq::N => "n",
            Seq::One => "1",
        }
    }

    fn involves_sum(self) -> bool {
        matches!(self, Seq::Tri | Seq::SumSq | Seq::SumCube | Seq::Geo)
    }
}

/// `Σ coeffs[i] · terms[i] = 0`, normalised: gcd 1, first coefficient > 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntRelation {
    pub terms: Vec<Seq>,
    pub coeffs: Vec<i64>,
    pub training_max: u32,
}

impl IntRelation {
    pub fn value(&self, n: u32) -> i128 {
        self.terms
            .iter()
            .zip(&self.coeffs)
            .map(|(t, c)| *c as i128 * t.eval(n))
            .sum()
    }

    pub fn holds(&self, n: u32) -> bool {
        self.value(n) == 0
    }

    fn side(&self, positive: bool) -> Vec<(i64, Seq)> {
        self.terms
            .iter()
            .zip(&self.coeffs)
            .filter(|(_, c)| (**c > 0) == positive)
            .map(|(t, c)| (c.abs(), *t))
            .collect()
    }

    fn render(side: &[(i64, Seq)], lean: bool) -> String {
        side.iter()
            .map(|(c, t)| {
                let body = if lean { t.lean() } else { t.math() };
                let atomic =
                    !body.contains(' ') || (body.starts_with('(') && body.ends_with(".sum"));
                match (*c, atomic) {
                    (1, _) => body.to_string(),
                    (c, true) => format!("{c} * {body}"),
                    (c, false) => format!("{c} * ({body})"),
                }
            })
            .collect::<Vec<_>>()
            .join(" + ")
    }

    pub fn lean_statement(&self) -> String {
        format!(
            "∀ n : Nat, {} = {}",
            Self::render(&self.side(true), true),
            Self::render(&self.side(false), true)
        )
    }

    pub fn math(&self) -> String {
        format!(
            "{} = {}",
            Self::render(&self.side(true), false),
            Self::render(&self.side(false), false)
        )
    }

    pub fn id(&self) -> String {
        let part = |side: Vec<(i64, Seq)>| {
            side.iter()
                .map(|(c, t)| {
                    if *c == 1 {
                        t.tag().to_string()
                    } else {
                        format!("{c}{}", t.tag())
                    }
                })
                .collect::<Vec<_>>()
                .join("-")
        };
        format!(
            "conj:seq-{}-eq-{}",
            part(self.side(true)),
            part(self.side(false))
        )
    }
}

/// Advance `c` to the next `c.len()`-subset of `0..n` in lexicographic order.
fn next_combination(c: &mut [usize], n: usize) -> bool {
    let k = c.len();
    for i in (0..k).rev() {
        if c[i] < n - k + i {
            c[i] += 1;
            for j in i + 1..k {
                c[j] = c[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}

/// PROMETHEUS for sequences: all minimal-support integer relations with
/// coefficients in `−bound..=bound` over at most `max_terms` invariants that
/// vanish on every `n ≤ training_max`.
pub fn discover(training_max: u32, bound: i64, max_terms: usize) -> Vec<IntRelation> {
    let table: Vec<Vec<i128>> = Seq::ALL
        .iter()
        .map(|s| (0..=training_max).map(|n| s.eval(n)).collect())
        .collect();
    let k_all = Seq::ALL.len();
    let mut found: Vec<IntRelation> = Vec::new();
    let mut supports: Vec<Vec<usize>> = Vec::new();
    for size in 2..=max_terms {
        let mut subset: Vec<usize> = (0..size).collect();
        loop {
            let dominated = supports
                .iter()
                .any(|s| s.iter().all(|i| subset.contains(i)));
            if !dominated {
                if let Some(coeffs) = search_coeffs(&table, &subset, bound) {
                    supports.push(subset.clone());
                    found.push(IntRelation {
                        terms: subset.iter().map(|&i| Seq::ALL[i]).collect(),
                        coeffs,
                        training_max,
                    });
                }
            }
            if !next_combination(&mut subset, k_all) {
                break;
            }
        }
    }
    found
}

/// Smallest-ℓ¹ normalised coefficient vector (all entries non-zero) for which
/// the combination vanishes on every training point, if any.
fn search_coeffs(table: &[Vec<i128>], subset: &[usize], bound: i64) -> Option<Vec<i64>> {
    let k = subset.len();
    let values: Vec<i64> = (-bound..=bound).filter(|c| *c != 0).collect();
    let mut idx = vec![0usize; k];
    let mut best: Option<(i64, Vec<i64>)> = None;
    loop {
        let coeffs: Vec<i64> = idx.iter().map(|&i| values[i]).collect();
        let normalised = coeffs[0] > 0 && coeffs.iter().fold(0, |g, c| gcd(g, *c)) == 1;
        if normalised {
            let vanishes = (0..table[0].len()).all(|p| {
                subset
                    .iter()
                    .zip(&coeffs)
                    .map(|(&s, &c)| c as i128 * table[s][p])
                    .sum::<i128>()
                    == 0
            });
            if vanishes {
                let l1: i64 = coeffs.iter().map(|c| c.abs()).sum();
                if best.as_ref().map(|(b, _)| l1 < *b).unwrap_or(true) {
                    best = Some((l1, coeffs));
                }
            }
        }
        let mut i = k;
        loop {
            if i == 0 {
                return best.map(|(_, c)| c);
            }
            i -= 1;
            idx[i] += 1;
            if idx[i] < values.len() {
                break;
            }
            idx[i] = 0;
        }
    }
}

/// Upper end of the exhaustive validation window.
pub const VALIDATION_MAX: u32 = 100;

#[derive(Clone, Debug)]
pub struct SeqConjecture {
    pub relation: IntRelation,
}

impl SeqConjecture {
    fn witness(&self) -> Option<u32> {
        (0..=VALIDATION_MAX).find(|&n| !self.relation.holds(n))
    }
}

/// Generic induction over `List.range`: unfold one step of every sum, expand
/// products, and let `omega` treat the remaining products as atoms.
pub fn list_induction_script() -> String {
    [
        "intro n",
        "induction n with",
        "| zero => simp",
        "| succ k ih =>",
        "  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,",
        "    List.sum_cons, List.sum_nil, Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add,",
        "    Nat.mul_one, Nat.one_mul, Nat.add_zero, Nat.zero_add] at *",
        "  omega",
    ]
    .join("\n")
}

impl Candidate for SeqConjecture {
    fn id(&self) -> String {
        self.relation.id()
    }
    fn english(&self) -> String {
        format!("For every natural n: {}.", self.relation.math())
    }
    fn lean_statement(&self) -> String {
        self.relation.lean_statement()
    }
    fn domain(&self) -> Domain {
        if self.relation.terms.iter().any(|t| t.involves_sum()) {
            Domain::Combinatorics
        } else {
            Domain::Algebra
        }
    }
    fn generator(&self) -> &'static str {
        "sequence_integer_relations"
    }
    fn rationale(&self) -> String {
        format!(
            "minimal-support integer relation (coefficients in −6..6) vanishing on every n ≤ {}",
            self.relation.training_max
        )
    }
    fn to_json(&self) -> Json {
        Json::obj()
            .with("id", Json::str(self.id()))
            .with("relation", Json::str(self.relation.math()))
            .with("lean_statement", Json::str(self.lean_statement()))
            .with(
                "terms",
                Json::arr(self.relation.terms.iter().map(|t| Json::str(t.tag()))),
            )
            .with(
                "coefficients",
                Json::arr(self.relation.coeffs.iter().map(|c| Json::int(*c as i128))),
            )
            .with(
                "training_window",
                Json::str(format!("0..={}", self.relation.training_max)),
            )
    }
    fn falsify(&self, _seed: u64) -> Falsification {
        match self.witness() {
            Some(n) => Falsification::Witness {
                summary: format!("witness n = {n} (exhaustive exact search)"),
                json: Json::obj()
                    .with("outcome", Json::str("counterexample"))
                    .with("witness", Json::int(n as i128))
                    .with("residual", Json::str(self.relation.value(n).to_string()))
                    .with(
                        "validation_window",
                        Json::str(format!("0..={VALIDATION_MAX}")),
                    ),
                certificate: ProofRequest {
                    theorem_name: format!(
                        "refute_{}",
                        self.id()
                            .chars()
                            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                            .collect::<String>()
                    ),
                    statement: format!("¬ ({})", self.lean_statement()),
                    script: format!("intro h\nhave h' := h {n}\nrevert h'\ndecide"),
                },
            },
            None => Falsification::Survived {
                summary: format!("exact check on every n ≤ {VALIDATION_MAX}"),
                json: Json::obj()
                    .with("outcome", Json::str("no_counterexample"))
                    .with(
                        "validation_window",
                        Json::str(format!("0..={VALIDATION_MAX}")),
                    )
                    .with(
                        "note",
                        Json::str("bounded evidence only; not a proof of the universal statement"),
                    ),
            },
        }
    }
    fn fact_domains(&self) -> Vec<Domain> {
        vec![Domain::Combinatorics, Domain::Algebra]
    }
    fn intro(&self) -> &'static str {
        "intro n"
    }
    fn fact_prefix(&self) -> &'static str {
        "∀ n : Nat,"
    }
    fn fact_args(&self) -> &'static str {
        "n"
    }
    fn structural_strategies(&self) -> Vec<(String, String)> {
        vec![("seq_induction_lists".to_string(), list_induction_script())]
    }
}

pub fn generate() -> Vec<SeqConjecture> {
    discover(5, 6, 4)
        .into_iter()
        .map(|relation| SeqConjecture { relation })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evaluators_match_closed_forms() {
        for n in 0..30u32 {
            let m = n as i128;
            assert_eq!(6 * Seq::SumSq.eval(n), (m - 1) * m * (2 * m - 1));
            assert_eq!(Seq::Geo.eval(n) + 1, Seq::Pow2.eval(n));
            assert_eq!(2 * Seq::Tri.eval(n), m * (m - 1));
        }
    }

    #[test]
    fn rendering_is_subtraction_free_and_parenthesised() {
        let r = IntRelation {
            terms: vec![Seq::SumSq, Seq::N3, Seq::N2, Seq::N],
            coeffs: vec![6, -2, 3, -1],
            training_max: 5,
        };
        assert_eq!(
            r.lean_statement(),
            "∀ n : Nat, 6 * ((List.range n).map (fun i => i * i)).sum + 3 * (n * n) = 2 * (n * n * n) + n"
        );
        assert_eq!(r.id(), "conj:seq-6sumsq-3n2-eq-2n3-n");
    }

    #[test]
    fn discovery_finds_true_relations_with_minimal_support() {
        let found = discover(5, 6, 4);
        let maths: Vec<String> = found.iter().map(|r| r.math()).collect();
        assert!(maths.contains(&"Σ2ⁱ + 1 = 2ⁿ".to_string()), "{maths:?}");
        assert!(maths.contains(&"2 * Σi + n = n²".to_string()), "{maths:?}");
        for r in &found {
            assert!((0..=5).all(|n| r.holds(n)));
        }
        // No kept support contains another kept support.
        for a in &found {
            for b in &found {
                if a != b {
                    assert!(!b.terms.iter().all(|t| a.terms.contains(t)));
                }
            }
        }
    }
}
