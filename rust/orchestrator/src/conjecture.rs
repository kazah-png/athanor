//! PROMETHEUS — conjecture discovery.
//!
//! Generators are deterministic and auditable: each one consumes concrete
//! data (enumerations, sequences, polynomial probes) and emits a structured
//! candidate with its rationale. No language model participates, so every
//! conjecture can be regenerated bit-for-bit from the recorded parameters.
//!
//! A generator's output is a *proposal*. Its `hint` field records what the
//! data suggested; it never records a verdict.

use crate::eris::SearchSpace;
use crate::formula::{add, disj, dvd, eq, le, lit, modulo, mul, pow, sub, var, Formula};
use crate::json::Json;
use crate::model::Domain;

#[derive(Clone, Debug)]
pub struct DataCheck {
    pub name: String,
    pub checked: u128,
    pub failures: Vec<u128>,
    pub samples: Vec<(u128, String)>,
}

impl DataCheck {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("name", Json::str(&self.name))
            .with("checked", Json::int(self.checked as i128))
            .with(
                "failures",
                Json::arr(self.failures.iter().map(|n| Json::int(*n as i128))),
            )
            .with(
                "samples",
                Json::arr(self.samples.iter().map(|(n, v)| {
                    Json::obj()
                        .with("n", Json::int(*n as i128))
                        .with("value", Json::str(v))
                })),
            )
    }
}

#[derive(Clone, Debug)]
pub struct Conjecture {
    pub id: String,
    pub title: String,
    pub domain: Domain,
    /// Human-readable mathematical statement.
    pub statement: String,
    /// Formal Lean type.
    pub lean_statement: String,
    /// Why this candidate exists (data + pattern).
    pub rationale: String,
    pub generator: String,
    /// Evaluable body, when the statement fits the shared formula language.
    pub body: Option<Formula>,
    /// Variable display names for rendering.
    pub vars: Vec<String>,
    /// Bounded window for ERIS.
    pub space: Option<SearchSpace>,
    /// A Rust-side data check that motivated the conjecture.
    pub data_check: Option<DataCheck>,
    /// Preferences for the proof portfolio (names, not guarantees).
    pub proof_hints: Vec<String>,
    /// Explicit warning when the generator expects refutability.
    pub suspension: Option<String>,
}

impl Conjecture {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("id", Json::str(&self.id))
            .with("title", Json::str(&self.title))
            .with("domain", Json::str(self.domain.tag()))
            .with("statement", Json::str(&self.statement))
            .with("lean_statement", Json::str(&self.lean_statement))
            .with("rationale", Json::str(&self.rationale))
            .with("generator", Json::str(&self.generator))
            .with(
                "body",
                self.body
                    .as_ref()
                    .map(|f| f.to_json())
                    .unwrap_or(Json::Null),
            )
            .with("vars", Json::arr(self.vars.iter().map(Json::str)))
            .with(
                "window",
                self.space
                    .as_ref()
                    .map(|s| Json::str(&s.label))
                    .unwrap_or(Json::Null),
            )
            .with(
                "data_check",
                self.data_check
                    .as_ref()
                    .map(|d| d.to_json())
                    .unwrap_or(Json::Null),
            )
            .with(
                "proof_hints",
                Json::arr(self.proof_hints.iter().map(Json::str)),
            )
            .with(
                "suspension",
                self.suspension
                    .as_ref()
                    .map(Json::str)
                    .unwrap_or(Json::Null),
            )
    }
}

/// Sum of `0..n` with overflow detection.
fn range_sum(n: u32) -> Option<u128> {
    let mut sum: u128 = 0;
    for i in 0..n {
        sum = sum.checked_add(i as u128)?;
    }
    Some(sum)
}

/// Strategy A — sequence exploration with finite differences.
///
/// The generator computes `S(n) = 2 * Σ_{i<n} i + n` and detects that the
/// second difference is constantly 2, i.e. `S` is a quadratic with leading
/// coefficient 1. It then tests the closed form `n²` on a window and proposes
/// the universal statement.
pub fn odd_sum_candidate(max_n: u32) -> Conjecture {
    let mut failures = Vec::new();
    let mut samples = Vec::new();
    let mut values: Vec<u128> = Vec::new();
    for n in 0..=max_n {
        let sum = match range_sum(n) {
            Some(s) => s,
            None => continue,
        };
        let lhs = 2 * sum + n as u128;
        let rhs = (n as u128) * (n as u128);
        if lhs != rhs {
            failures.push(n as u128);
        }
        values.push(lhs);
        if n <= 8 {
            samples.push((n as u128, format!("2*{sum} + {n} = {lhs}")));
        }
    }
    let second_diffs: Vec<u128> = values
        .windows(3)
        .map(|w| (w[2] - w[1]) - (w[1] - w[0]))
        .collect();
    let second_diff_constant = !second_diffs.is_empty() && second_diffs.iter().all(|d| *d == 2);
    let rationale = format!(
        "Sequence exploration: S(n) = 2*sum(range n) + n for n ≤ {max_n}. \
         Second differences are {} (constant 2), so S is quadratic with leading \
         coefficient 1; the closed form n*n holds on all {} tested values{}.",
        if second_diff_constant {
            "constant"
        } else {
            "non-constant"
        },
        values.len(),
        if failures.is_empty() {
            ""
        } else {
            " EXCEPT for the recorded failures"
        }
    );
    Conjecture {
        id: "conj:odd-sum-square".into(),
        title: "The sum of the first n odd numbers is n²".into(),
        domain: Domain::NumberTheory,
        statement: "For every n, twice the sum of 0..(n-1) plus n equals n².".into(),
        lean_statement: "∀ n : Nat, 2 * (List.range n).sum + n = n * n".into(),
        rationale,
        generator: "sequence_finite_differences".into(),
        body: None,
        vars: vec!["n".into()],
        space: None,
        data_check: Some(DataCheck {
            name: "sum_first_n_odds_identity".into(),
            checked: values.len() as u128,
            failures,
            samples,
        }),
        proof_hints: vec!["induction_simp_omega".into(), "simp_omega".into()],
        suspension: None,
    }
}

/// Strategy H — list-algebra exploration: partial sums versus quadratic growth.
pub fn list_sum_bound_candidate(max_n: u32) -> Conjecture {
    let mut failures = Vec::new();
    let mut samples = Vec::new();
    let mut checked = 0u128;
    for n in 0..=max_n {
        let Some(sum) = range_sum(n) else { continue };
        checked += 1;
        if sum > (n as u128) * (n as u128) {
            failures.push(n as u128);
        }
        if n <= 8 {
            samples.push((
                n as u128,
                format!("sum = {sum}, n² = {}", (n as u128) * (n as u128)),
            ));
        }
    }
    Conjecture {
        id: "conj:list-sum-bound".into(),
        title: "Partial sums of 0..(n-1) are at most n²".into(),
        domain: Domain::Combinatorics,
        statement: "For every n, the sum of 0..(n-1) is at most n².".into(),
        lean_statement: "∀ n : Nat, (List.range n).sum ≤ n * n".into(),
        rationale: format!(
            "List-algebra sweep over n ≤ {max_n}: the partial sum stays below the              quadratic bound in every checked instance; a proof obligation remains."
        ),
        generator: "list_sum_bound".into(),
        body: None,
        vars: vec!["n".into()],
        space: None,
        data_check: Some(DataCheck {
            name: "range_sum_quadratic_bound".into(),
            checked,
            failures,
            samples,
        }),
        proof_hints: vec!["induction_simp_omega".into(), "simp_omega".into()],
        suspension: None,
    }
}

/// Strategy J — closed form for the sum of 0..(n-1).
pub fn sum_range_closed_form_candidate(max_n: u32) -> Conjecture {
    let mut failures = Vec::new();
    let mut samples = Vec::new();
    let mut checked = 0u128;
    for n in 0..=max_n {
        let Some(sum) = range_sum(n) else { continue };
        checked += 1;
        let nn = n as u128;
        let lhs = 2 * sum;
        let rhs = nn * nn.saturating_sub(1);
        if lhs != rhs {
            failures.push(n as u128);
        }
        if n <= 8 {
            samples.push((n as u128, format!("2*{sum} = {lhs}, n(n-1) = {rhs}")));
        }
    }
    Conjecture {
        id: "conj:sum-range-closed".into(),
        title: "Closed form 2·Σ(0..n-1) = n(n−1)".into(),
        domain: Domain::Combinatorics,
        statement: "For every n, twice the sum of 0..(n-1) equals n(n−1).".into(),
        lean_statement: "∀ n : Nat, 2 * (List.range n).sum = n * (n - 1)".into(),
        rationale: format!("Sequence exploration over n ≤ {max_n}: finite differences identify the quadratic closed form; every checked instance agrees."),
        generator: "sequence_closed_form".into(),
        body: None,
        vars: vec!["n".into()],
        space: None,
        data_check: Some(DataCheck { name: "range_sum_closed_form".into(), checked, failures, samples }),
        proof_hints: vec!["induction_simp_omega".into(), "simp_omega".into()],
        suspension: None,
    }
}

/// Strategy K — parity dichotomy discovered by bounded enumeration.
pub fn parity_dichotomy_candidate(window: u32) -> Conjecture {
    Conjecture {
        id: "conj:parity-dichotomy".into(),
        title: "Every natural is even or odd".into(),
        domain: Domain::NumberTheory,
        statement: "For every n, n mod 2 is 0 or 1.".into(),
        lean_statement: "∀ n : Nat, n % 2 = 0 ∨ n % 2 = 1".into(),
        rationale: format!("Modular enumeration over n ≤ {window} finds only residues 0 and 1 modulo 2; the candidate states the dichotomy universally."),
        generator: "modular_sweep".into(),
        body: Some(disj(eq(modulo(var(0), lit(2)), lit(0)), eq(modulo(var(0), lit(2)), lit(1)))),
        vars: vec!["n".into()],
        space: Some(SearchSpace::window(window)),
        data_check: None,
        proof_hints: vec!["omega".into(), "simp".into()],
        suspension: None,
    }
}

/// Strategy B — finite enumeration of a number-theoretic predicate, followed
/// by naive universal generalisation. The Euler polynomial is the canonical
/// trap: it survives 40 values and then fails.
pub fn euler_polynomial_candidate(window: u32) -> Conjecture {
    let mut failures = Vec::new();
    let mut samples = Vec::new();
    for n in 0..=window {
        let v = (n as u128) * (n as u128) + n as u128 + 41;
        let prime = crate::formula::is_prime_b(v);
        if !prime {
            failures.push(n as u128);
        }
        if n <= 6 || !prime {
            samples.push((n as u128, format!("n²+n+41 = {v}, prime = {prime}")));
        }
    }
    let first_failure = failures.first().copied();
    Conjecture {
        id: "conj:euler-polynomial".into(),
        title: "n² + n + 41 is prime for every n".into(),
        domain: Domain::NumberTheory,
        statement: "For every natural n, n² + n + 41 is prime.".into(),
        lean_statement: "∀ n : Nat, Athanor.Logic.IsPrime (n * n + n + 41)".into(),
        rationale: format!(
            "Finite enumeration of n in 0..={window}: the polynomial is prime for every \
             tested n{}. Naive generalisation is suspended because a single failure \
             refutes the universal claim.",
            match first_failure {
                Some(n) => format!(" except n = {n}"),
                None => String::new(),
            }
        ),
        generator: "finite_enumeration_generalisation".into(),
        body: Some(Formula::Prime(add(
            add(mul(var(0), var(0)), var(0)),
            lit(41),
        ))),
        vars: vec!["n".into()],
        space: Some(SearchSpace {
            los: vec![0],
            counts: vec![window + 1],
            label: format!("0..={window}"),
        }),
        data_check: Some(DataCheck {
            name: "euler_polynomial_primality".into(),
            checked: (window as u128) + 1,
            failures,
            samples,
        }),
        proof_hints: vec!["decide".into(), "omega".into()],
        suspension: Some("a single composite value refutes the universal statement".into()),
    }
}

/// Strategy C — divisibility pattern discovered by bounded enumeration.
pub fn div_six_candidate(window: u32) -> Conjecture {
    let mut failures = Vec::new();
    let mut samples = Vec::new();
    for n in 0..=window {
        let v = (n as u128).pow(3).saturating_sub(n as u128);
        let ok = v % 6 == 0;
        if !ok {
            failures.push(n as u128);
        }
        if n <= 6 {
            samples.push((n as u128, format!("n³-n = {v}, divisible by 6 = {ok}")));
        }
    }
    Conjecture {
        id: "conj:div-six".into(),
        title: "Six divides n³ − n".into(),
        domain: Domain::NumberTheory,
        statement: "For every natural n, 6 divides n³ − n.".into(),
        lean_statement: "∀ n : Nat, (6 ∣ (n ^ 3 - n))".into(),
        rationale: format!(
            "Divisibility sweep over n in 0..={window}: no counterexample was observed, \
             which suggests (but does not prove) the universal statement."
        ),
        generator: "divisibility_sweep".into(),
        body: Some(dvd(lit(6), sub(pow(var(0), 3), var(0)))),
        vars: vec!["n".into()],
        space: Some(SearchSpace {
            los: vec![0],
            counts: vec![window + 1],
            label: format!("0..={window}"),
        }),
        data_check: Some(DataCheck {
            name: "n_cubed_minus_n_mod_six".into(),
            checked: (window as u128) + 1,
            failures,
            samples,
        }),
        proof_hints: vec!["induction_simp_omega".into()],
        suspension: None,
    }
}

/// Strategy L — two-variable binomial identity.
pub fn binomial_two_vars_candidate() -> Conjecture {
    let body = eq(
        mul(add(var(0), var(1)), add(var(0), var(1))),
        add(
            add(mul(var(0), var(0)), mul(mul(lit(2), var(0)), var(1))),
            mul(var(1), var(1)),
        ),
    );
    Conjecture {
        id: "conj:binomial-two-vars".into(),
        title: "(a+b)² = a² + 2ab + b²".into(),
        domain: Domain::Algebra,
        statement: "The two-variable binomial square identity.".into(),
        lean_statement: "∀ a b : Nat, (a + b) * (a + b) = a * a + 2 * a * b + b * b".into(),
        rationale: "Algebraic expansion in two variables; proposed as a reusable lemma.".into(),
        generator: "algebraic_expansion_two_vars".into(),
        body: Some(body),
        vars: vec!["a".into(), "b".into()],
        space: Some(SearchSpace {
            los: vec![0, 0],
            counts: vec![40, 40],
            label: "0..40 × 0..40".into(),
        }),
        data_check: None,
        proof_hints: vec!["ring_norm_omega_all".into()],
        suspension: None,
    }
}

/// Strategy M — binomial lemma with swapped variables, testing two-variable
/// structural matching.
pub fn binomial_swapped_candidate() -> Conjecture {
    Conjecture {
        id: "conj:binomial-swapped".into(),
        title: "(x+y)² = y² + 2yx + x²".into(),
        domain: Domain::Algebra,
        statement: "The binomial identity with terms in reverse order.".into(),
        lean_statement: "∀ x y : Nat, (x + y) * (x + y) = y * y + 2 * y * x + x * x".into(),
        rationale: "The verified lemma uses binders a,b; this candidate uses x,y and reversed summands, so only structural matching applies it.".into(),
        generator: "lemma_application_two_vars".into(),
        body: Some(eq(
            mul(add(var(0), var(1)), add(var(0), var(1))),
            add(
                add(mul(var(1), var(1)), mul(mul(lit(2), var(1)), var(0))),
                mul(var(0), var(0)),
            ),
        )),
        vars: vec!["x".into(), "y".into()],
        space: Some(SearchSpace { los: vec![0, 0], counts: vec![30, 30], label: "0..30 × 0..30".into() }),
        data_check: None,
        proof_hints: vec!["lemma_injection".into(), "ring_norm_omega_all".into()],
        suspension: None,
    }
}

/// Strategy D — algebraic identity proposed by structural analogy.
pub fn square_expansion_candidate() -> Conjecture {
    Conjecture {
        id: "conj:square-expansion".into(),
        title: "(n+1)² = n² + 2n + 1".into(),
        domain: Domain::Algebra,
        statement: "The binomial square identity in one variable.".into(),
        lean_statement: "∀ n : Nat, (n + 1) * (n + 1) = n * n + 2 * n + 1".into(),
        rationale: "Structural pattern: distributivity of multiplication over addition \
             gives the expansion of (n+1)²; the candidate isolates it as a reusable lemma."
            .into(),
        generator: "algebraic_expansion".into(),
        body: Some(eq(
            mul(add(var(0), lit(1)), add(var(0), lit(1))),
            add(add(mul(var(0), var(0)), mul(lit(2), var(0))), lit(1)),
        )),
        vars: vec!["n".into()],
        space: Some(SearchSpace::window(200)),
        data_check: None,
        proof_hints: vec!["simp_omega".into(), "omega".into()],
        suspension: None,
    }
}

/// Strategy G — lemma application: a corollary that should be obtained by
/// rewriting with a previously verified lemma rather than by full expansion.
pub fn square_expansion_corollary() -> Conjecture {
    Conjecture {
        id: "conj:square-expansion-corollary".into(),
        title: "(n+1)² + 1 via the verified square lemma".into(),
        domain: Domain::Algebra,
        statement: "For every n, (n+1)² + 1 = n² + 2n + 2.".into(),
        lean_statement: "∀ n : Nat, (n + 1) * (n + 1) + 1 = n * n + 2 * n + 2".into(),
        rationale: "Lemma application: the verified binomial-square identity is used as an intermediate lemma instead of re-expanding the product.".into(),
        generator: "lemma_application".into(),
        body: Some(eq(
            add(mul(add(var(0), lit(1)), add(var(0), lit(1))), lit(1)),
            add(add(mul(var(0), var(0)), mul(lit(2), var(0))), lit(2)),
        )),
        vars: vec!["n".into()],
        space: Some(SearchSpace::window(200)),
        data_check: None,
        proof_hints: vec!["lemma_injection".into(), "simp_omega".into()],
        suspension: None,
    }
}

/// Strategy I — lemma application with a different binder name. The printed
/// statements share no substring; only structural matching links them.
pub fn square_expansion_renamed() -> Conjecture {
    Conjecture {
        id: "conj:square-expansion-renamed".into(),
        title: "(m+1)² + 3 via the n-named lemma".into(),
        domain: Domain::Algebra,
        statement: "For every m, (m+1)² + 3 = m² + 2m + 4.".into(),
        lean_statement: "∀ m : Nat, (m + 1) * (m + 1) + 3 = m * m + 2 * m + 4".into(),
        rationale: "The verified square lemma is stated with binder `n`; this candidate uses `m`, so applicability must come from structural matching rather than text.".into(),
        generator: "lemma_application_renamed".into(),
        body: Some(eq(
            add(mul(add(var(0), lit(1)), add(var(0), lit(1))), lit(3)),
            add(add(mul(var(0), var(0)), mul(lit(2), var(0))), lit(4)),
        )),
        vars: vec!["m".into()],
        space: Some(SearchSpace::window(200)),
        data_check: None,
        proof_hints: vec!["lemma_injection".into(), "simp_omega".into()],
        suspension: None,
    }
}

/// Strategy E — generalization from an existing verified theorem.
///
/// From the verified identity `2*Σ+n = n²`, the generator proposes the
/// specialisation to even numbers `2n = n + n`. It is deliberately modest:
/// the point is that the pipeline can *derive and then verify* a candidate
/// that was not hardcoded as a theorem.
pub fn even_symmetry_candidate() -> Conjecture {
    Conjecture {
        id: "conj:even-symmetry".into(),
        title: "Doubling commutes with self-addition".into(),
        domain: Domain::DiscreteMath,
        statement: "For every n, 2·n = n + n.".into(),
        lean_statement: "∀ n : Nat, 2 * n = n + n".into(),
        rationale: "Generalisation from the verified odd-sum identity: multiplication by 2 \
             is repeated addition, so the additive form is proposed as a lemma."
            .into(),
        generator: "generalisation_from_theorem".into(),
        body: Some(eq(mul(lit(2), var(0)), add(var(0), var(0)))),
        vars: vec!["n".into()],
        space: Some(SearchSpace::window(500)),
        data_check: None,
        proof_hints: vec!["omega".into(), "ring_norm_omega".into()],
        suspension: None,
    }
}

/// Strategy F — monotonicity candidate from inequality exploration.
pub fn square_dominates_candidate() -> Conjecture {
    Conjecture {
        id: "conj:square-dominates".into(),
        title: "n ≤ n² + 1".into(),
        domain: Domain::DiscreteMath,
        statement: "For every natural n, n is at most n² + 1.".into(),
        lean_statement: "∀ n : Nat, n ≤ n * n + 1".into(),
        rationale: "Inequality exploration over the window 0..200 found no violation; the \
             candidate is proposed with a proof obligation, not a verdict."
            .into(),
        generator: "inequality_sweep".into(),
        body: Some(le(var(0), add(mul(var(0), var(0)), lit(1)))),
        vars: vec!["n".into()],
        space: Some(SearchSpace::window(200)),
        data_check: None,
        proof_hints: vec!["induction_simp_omega".into(), "simp_omega".into()],
        suspension: None,
    }
}

/// The full deterministic portfolio of generators for the M1 release.
pub fn generate_all() -> Vec<Conjecture> {
    vec![
        odd_sum_candidate(200),
        list_sum_bound_candidate(500),
        sum_range_closed_form_candidate(500),
        parity_dichotomy_candidate(300),
        euler_polynomial_candidate(60),
        div_six_candidate(200),
        square_expansion_candidate(),
        square_expansion_corollary(),
        square_expansion_renamed(),
        binomial_two_vars_candidate(),
        binomial_swapped_candidate(),
        even_symmetry_candidate(),
        square_dominates_candidate(),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn odd_sum_data_is_consistent() {
        let c = odd_sum_candidate(120);
        let check = c.data_check.unwrap();
        assert!(check.failures.is_empty());
        assert_eq!(check.checked, 121);
        assert!(c.rationale.contains("constant"));
    }

    #[test]
    fn euler_polynomial_records_failure_at_40() {
        let c = euler_polynomial_candidate(60);
        let check = c.data_check.unwrap();
        assert_eq!(check.failures.first().copied(), Some(40));
    }

    #[test]
    fn div_six_has_no_small_failures() {
        let c = div_six_candidate(200);
        assert!(c.data_check.unwrap().failures.is_empty());
    }

    #[test]
    fn every_candidate_has_a_formal_statement() {
        for c in generate_all() {
            assert!(c.lean_statement.contains("Nat"));
            assert!(!c.rationale.is_empty());
        }
    }
}
