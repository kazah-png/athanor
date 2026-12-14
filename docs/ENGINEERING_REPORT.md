# Engineering report — ATHANOR 0.1.0 (M0/M1)

Statuses are used strictly: **IMPLEMENTED**, **COMPILED**, **FORMALLY
VERIFIED**, **TESTED**, **PARTIAL**, **PLANNED**, **BLOCKED**.

## A. Environment detected

| Item | Value |
|---|---|
| OS / arch | Windows 10.0.26300, x86_64 |
| CPU / RAM / disk | 12 threads; ~16 GB; 329 GB free on C: |
| GPU | NVIDIA RTX 4060 (8 GB) — unused |
| Lean | 4.36.0 (`x86_64-w64-windows-gnu`), installed via elan 4.5.0 |
| Lake | 5.0.0-src+611c117 |
| Rust | rustc/cargo 1.98.1 |
| Python | 3.11 / 3.14 available |
| Julia | **not installed** |
| SWI-Prolog | **not installed** |
| Network | GitHub, lean-lang, PyPI reachable |
| Mathlib | not installed (deliberately not used) |

## B. Architecture implemented

Lean trusted core (epistemic model, typed statements, formula language with
kernel-proved soundness, trust policy, JSON CLI) + Rust orchestrator
(PROMETHEUS, ERIS, ARCHIMEDES, DAEDALUS, JANUS, HERMES, verifier, persistent
graph, pipeline, benchmarks, CLI) + Python AI adapter (deterministic fallback,
no provider configured).

## C. Files created

* Lean: `lakefile.lean`, `lean-toolchain`, `Athanor.lean`,
  `Athanor/Core/Epistemic.lean`, `Athanor/Core/Signature.lean`,
  `Athanor/Logic/Formula.lean`, `Athanor/Verification/Trust.lean`,
  `Athanor/Examples/Foundation.lean`, `Athanor/CLI.lean`.
* Rust: `rust/orchestrator/src/{json,model,store,formula,eris,conjecture,
  archimedes,daedalus,janus,hermes,lean,pipeline,bench,main,lib}.rs`,
  `tests/integration.rs`, `Cargo.toml`.
* Python: `python/integrations/provider.py`, `python/README.md`.
* Docs: `README.md`, `docs/{ARCHITECTURE,EPISTEMICS,TRUST,ROADMAP,
  ENGINEERING_REPORT}.md`, `CONTRIBUTING.md`, `CHANGELOG.md`.
* Build/CI: `Makefile`, `Cargo.toml`, `.github/workflows/ci.yml`,
  `.gitignore`, `LICENSE`, `CITATION.cff`.
* Benchmarks: `benchmarks/last.json`, `benchmarks/README.md`.

No unrelated user files in the workspace were modified.

## D. Working subsystems

* Epistemic state machine with proved invariants — FORMALLY VERIFIED.
* Formula language + `evalB` + `evalB_correct` — FORMALLY VERIFIED.
* Primality bridge `isPrimeB_spec` and concrete prime/composite facts —
  FORMALLY VERIFIED.
* Knowledge graph (persistence, revisions, queries, integrity) — TESTED.
* Lean↔Rust transition parity — TESTED (100/100 pairs).
* Generators, ERIS search/shrinking, certificates — TESTED; certificates
  kernel-accepted.
* Proof portfolio + minimisation — TESTED; proofs kernel-accepted.
* Experiments, reports, benchmark suite, JANUS regression gate — TESTED.

## E. Lean theorems actually verified

* `Athanor.Examples.sum_first_n_odds`, `window_check_sound`, `prime_41`,
  `not_prime_1681`, `dvd_1681`, `euler_poly_prime_below_40`,
  `euler_poly_fails_at_40`.
* `Athanor.Logic.evalB_correct`, `evalB_true_iff_holds`,
  `evalB_false_iff_not_holds`, `isPrimeB_spec`, `allOpt_sound`,
  `allOpt_false`, `anyOpt_true`, `anyOpt_false`.
* `Athanor.Core.{transition_refl, refuted_terminal,
  experimental_support_is_not_proof, proposal_cannot_be_verified,
  verification_requires_attempt, failed_search_is_not_refutation,
  refutation_needs_investigation, advance_rejects_illegal_transition,
  advance_verified_requires_formal_statement}`.
* `Athanor.Verification.{sorry_not_trusted, propext_trusted, choice_trusted,
  quot_trusted}`.

All checked by `lake build`; `#print axioms` reports only `propext`,
`Quot.sound` (and `Classical.choice` where noted).

## F. Conjectures generated

Six deterministic candidates: odd-sum square identity, Euler polynomial
primality, 6 ∣ n³−n, binomial square expansion, doubling symmetry, n ≤ n²+1.
Each carries a rationale, a data check over a recorded window and a formal
Lean statement.

## G. Counterexamples discovered

* Euler polynomial: n = 40, value 1681 = 41². Witness minimised by the search
  (`shrink_steps` recorded), trace stored, certificate
  `evalB (prime (n²+n+41)) (n:=40) = some false` accepted by the kernel
  (axioms `[propext]`).
* Benchmark additionally refuted `n² = n + n` at n = 1, certificate accepted.

## H. Experiments executed

* Partial sums of odd numbers (n ≤ 100), exact.
* σ(n) parity sweep (n ≤ 500) — the sweep refuted a wrong hypothesis (σ odd
  iff square) and identified the correct statement (square **or twice a
  square**), recorded in the experiment note.
* Collatz stopping times (n ≤ 20 000, step cap recorded).
* Handshake lemma on 25 pseudo-random graphs (seed recorded).

## I. Build commands and results

| Command | Result |
|---|---|
| `lake build` | success, 23 jobs |
| `cargo build --release` | success |
| `cargo test` | 38 unit + 6 integration tests pass |
| `athanor demo …` | 4 verified, 1 refuted, 1 inconclusive, integrity OK |
| `athanor bench …` | 8/8 formalised, 5 verified, 2 refuted, 1 inconclusive |

## J. Test results

Unit tests (38) cover JSON, model/transitions, store round-trips, formula
evaluation, ERIS shrinking, experiments, JANUS statistics, token scanning and
axiom parsing. Integration tests cross the trust boundary: transition parity
with the Lean core, kernel-accepted Euler certificate, acceptance of true
theorems, rejection of false claims and `sorry`, differential evaluator
checks, persistence/integrity/cycle detection.

## K. Dependencies installed

* elan 4.5.0 + Lean/Lake 4.36.0 (downloaded from `releases.lean-lang.org`).
* No Rust crates added; no Python packages installed; no Mathlib.

## L. External integrations

* AI providers: **not configured**. The Python adapter reports
  `configured=false`; the pipeline runs entirely on deterministic strategies.
* Julia numerical backend: **BLOCKED** (no interpreter).
* Prolog: **BLOCKED** (no interpreter).

## M. Known limitations

* Fixed tactic portfolio; failure is `inconclusive`, never falsity.
* `omega` is linear, so nonlinear goals need explicit normalisation scripts.
* Bounded searches are bounded; reports say so.
* No literature review; novelty is never claimed.
* FNV-1a labels are change detectors, not signatures.
* Lemma synthesis stops at independently verified candidates; automatic proof
  restructuring is planned.
* The knowledge store is single-writer; concurrent campaigns are not yet
  supported.

## N. Security and trust assumptions

* TCB: Lean kernel + trusted core + verifier + policy.
* Banned tokens and `#print axioms` enforcement; missing reports reject.
* Generated sources, model output and imported claims are untrusted.
* Axioms are policy, not data; axiom-dependent results expose assumptions.
* Lean runs with user permissions (not sandboxed).

## O. Next recommended milestone

M5 continuation: replace the fixed portfolio ordering with a benchmark-driven
selector that uses JANUS measurements (success and cost by goal shape), add
lemma-aware proof assembly with mandatory re-verification, and extend ERIS to
small symbolic domains. In parallel, integrate an optional AI provider
strictly as a proposal source, keeping the four acceptance conditions
unchanged.

## P. Continuation after publication (v0.2.0)

Added after the first public commit:

* **JANUS-ordered portfolio.** Strategy statistics are persisted in
  `benchmarks/strategy_stats.json` and used to order ARCHIMEDES: hints first,
  then empirical success rate and mean cost. Verdicts are unchanged; only the
  order (and cost) changes. `athanor janus` prints the table.
* **Randomized ERIS stage.** When the exhaustive window has ≥ 500 instances, a
  deterministic 5 000-sample search runs with a seed derived from the
  conjecture id. Witnesses still require kernel certificates.
* **Finite verified lemma** `Athanor.Examples.div_six_below_200`
  (`(List.range 200).all (fun n => decide (6 ∣ n ^ 3 - n)) = true`,
  axiom `propext`), linked to `conj:div-six` by a `supports` edge that states
  explicitly that the universal claim remains open.
* **Measured effect.** Cold benchmark: 5 verified / 2 refuted / 1 inconclusive
  in 191.9 s; second run with the JANUS prior: identical verdicts in 180.4 s.
* **Graph after the run:** 25 nodes, 21 edges, integrity OK; 11 kernel-verified
  nodes with recorded axiom lists.
* **Tests:** 38 unit + 6 integration, clippy and rustfmt clean.

## Q. Continuation v0.3.0 — lemma-aware assembly

* ARCHIMEDES now classifies goals (`closed`, `existential`, `universal_linear`,
  `universal_nonlinear`) and prunes inapplicable tactics before invoking the
  kernel.
* Verified universal lemmas are inlined as local `have`s, rewritten with
  `simp only`, and the whole candidate is recompiled. Winning strategies record
  `used_lemmas`, and the pipeline adds a `depends_on` edge to the lemma node.
* New candidate `conj:square-expansion-corollary` is proved in **one attempt**
  by inlining `conj:square-expansion` (the verified binomial-square identity);
  the generated source shows the inlined lemma explicitly, and the graph now
  has 27 nodes / 24 edges with integrity OK.
* Hint ordering bug fixed: strategies are now emitted in the exact order the
  generator requested.
* Benchmarks remain 5 verified / 2 refuted / 1 inconclusive; total time
  175.2 s. Tests: 40 unit + 6 integration; clippy/rustfmt clean.

## R. Continuation v0.3.1 — trust hardening

* Axiom reports must reference the fully qualified theorem name and appear
  exactly once; forged reports printed by a script are rejected as ambiguous.
  The report count is persisted.
* JSON imports are depth-limited (256) to prevent stack exhaustion.
* Lemma applicability uses structural subterm matching over the AST, so
  variable names in statements no longer matter; substring matching remains a
  fallback.
* End-to-end run unchanged: 5 verified / 1 refuted / 1 inconclusive,
  integrity OK; corollary still proved by `lemma_injection`.
* Tests: 43 unit + 6 integration; clippy/rustfmt clean.

## S. Continuation v0.4.0 — persistent lemma library

* `pipeline::load_lemmas` reconstructs reusable lemmas from verified graph
  nodes (statement + recorded script + structured body); every run starts with
  this library, so knowledge survives process restarts.
* `athanor prove "<statement>"` searches with the persisted lemmas and JANUS
  prior and prints the winning script, attempts and lemma provenance without
  modifying the graph.
* Demonstrated in a fresh process: 5 lemmas available, target proved in one
  attempt by inlining `conj:square-expansion`.
* Integration test covers lemma extraction after closing and reopening the
  store.
* Lean invocations now retry transient Windows access-denied races (observed
  once while creating fresh artifacts); a genuine rejection is unchanged.
* Benchmark: 5 verified / 2 refuted / 1 inconclusive in 136.8 s.
* Tests: 43 unit + 7 integration; clippy/rustfmt clean.

## T. Continuation v0.5.0 — unification and combinatorics

* Lemma applicability uses first-order matching: variables bind to arbitrary
  target subterms with consistency; printed binder names are irrelevant.
* `conj:square-expansion-renamed` (binder `m`) is proved in one attempt by the
  lemma stated with binder `n`, exercising the new matcher end-to-end.
* Added and verified `conj:list-sum-bound`
  (`∀ n, (List.range n).sum ≤ n * n`) by induction and normalisation; the demo
  now reports 7 verified / 1 refuted / 1 inconclusive, integrity OK.
* Benchmark stable at 5 verified / 2 refuted / 1 inconclusive in 132.0 s.
* Tests: 45 unit + 7 integration; clippy/rustfmt clean.

## U. Continuation v0.6.0 — two-variable algebra and modular parity

* `ring_norm_omega_all` introduces every binder and normalises with AC before
  `omega`; it proves the two-variable binomial identity.
* Parity dichotomy proved by `omega`.
* Two-variable lemma matching demonstrated: the `a,b` binomial lemma proves a
  `x,y` statement with reversed summands in one attempt.
* New open candidate `2·Σ = n(n−1)`: six bounded attempts fail and the data
  window has no counterexample, so it is recorded as **inconclusive**.
* Demo: 10 verified / 1 refuted / 2 inconclusive, integrity OK.
* Tests: 45 unit + 7 integration; clippy/rustfmt clean.

## V. Continuation v0.7.0 — per-shape learning and broader benchmarks

* JANUS stores observations globally and per goal shape; ARCHIMEDES prefers the
  shape-specific ranking. Current top strategies: `omega` for
  `universal_linear`, `lemma_injection` for `universal_nonlinear`.
* `query lemmas` exposes the persistent library (10 lemmas after the demo).
* Benchmark expanded to 11 problems (parity, binomial, open closed form):
  11/11 formalised, 7 verified, 2 refuted, 2 inconclusive in 178.8 s.
* Demo unchanged: 10 verified / 1 refuted / 2 inconclusive; 38 nodes,
  36 edges, integrity OK.
* Tests: 45 unit + 7 integration; clippy/rustfmt clean.

## W. Continuation v0.8.0 — graph theory and foundation audit

* `Athanor/Graph/EdgeList.lean` compiles under Lean 4.36.0 with no `sorry`.
  `#print axioms` for `handshake` and `degreeSum_even`: `propext`,
  `Classical.choice`, `Quot.sound`; for `wellFormedB_spec`: `propext`,
  `Quot.sound`.
* Previously the axiom sets of seeded theorems were written by hand in
  `pipeline.rs` and never checked. `athanor audit` now re-checks the
  statement (`example : stmt := proof`) and the axioms. Result: 9/9
  consistent.
* Negative controls (integration tests): replacing `2 * g.length` with
  `3 * g.length` fails `statement_matches`; omitting `Classical.choice` fails
  `axioms_match`.
* Demo: 10 verified / 1 refuted / 2 inconclusive; 44 nodes, 43 edges;
  integrity OK.
* Tests: 45 unit + 9 integration; clippy/rustfmt clean.

## X. Continuation v0.9.0 — graph conjectures end to end

Pipeline: training window (25 edge lists) → 11 candidates → validation
window (77,633 edge lists, exhaustive) + 20,000 seeded random graphs →
kernel.

| Conjecture | Outcome | Evidence |
|---|---|---|
| degree sum even | `formally_verified` | `handshake`; rediscovery of `thm:degree-sum-even` (EquivalentTo) |
| odd-degree count even | `formally_verified` | `handshake` + `oddCount_parity` (minimised from 3 facts) |
| edges ≤ degree sum | `formally_verified` | `handshake` |
| degree sum = 2·edges | `formally_verified` | `handshake` (restatement of the library lemma) |
| loops ≤ edges | `formally_verified` | `loopCount_le_length` (restatement) |
| loops ≤ degree sum | `formally_verified` | `handshake` + `loopCount_le_length` |
| edges ≤ 2·vertices | `refuted` | `[(0,0),(0,0),(0,0)]`, n = 1; kernel certificate |
| loops ≤ 2·vertices | `refuted` | same witness; kernel certificate |
| odd count ≤ vertices | `inconclusive` | no counterexample; no fact-based proof |
| odd count ≤ 2·edges | `inconclusive` | idem |
| odd count ≤ degree sum | `inconclusive` | idem |

Honest reading: none of these is new mathematics. The two refutations are
genuine over-generalisations from the training window, caught by the larger
window. Two key lemmas (`oddCount_parity`, `loopCount_le_length`) were written
by hand; the system composed them, it did not discover them.

The foundation audit caught a mistake made while seeding: the axiom set of
`loopCount_le_length` was recorded as classical; the kernel reports only
`propext`, `Quot.sound`. Fixed in the registry.

Tests: 48 unit + 10 integration; clippy/rustfmt clean. Demo wall time ≈ 10 min
on this machine (dominated by Lean checks). Benchmark not re-run: the numeric
proof path is unchanged.

## Y. Discovered intermediate lemmas in graph theory

* Generic induction strategy on the vertex count (no statement-specific
  content) proves `odd count ≤ vertices` and `odd count ≤ degree sum`.
* Verified graph conjectures are offered as facts to later proofs. Generated
  proofs are not importable, so the lemma is inlined with its accepted script
  and the kernel re-checks it in the new file: reuse adds no trust.
* Round 2 re-attempts inconclusive conjectures with the lemmas discovered in
  round 1, skipping scripts already tried.
* `odd count ≤ 2·edges` (inconclusive before) is now proved in round 2 from
  `odd count ≤ degree sum` (proved by induction) and `degree sum = 2·edges`
  (proved from the handshake lemma): the first intermediate lemma in ATHANOR
  that was proved by the system and then used by it.
* Graph run: 9 verified, 2 refuted, 0 inconclusive. Demo total: 19 verified /
  3 refuted / 2 inconclusive (the two numeric open cases); 72 nodes, 109
  edges; integrity OK; audit 11/11. Wall time ≈ 11.5 min.
* Honest reading: these are textbook facts. What is new for the system is the
  mechanism (propose → falsify → prove → reuse), not the mathematics.
* Tests: 49 unit + 10 integration; clippy/rustfmt clean.

## Z. Shape-derived strategies close the two open number-theory cases

* `residue_cases_omega` is generated from the AST of `∀ n, m ∣ e(n)` (literal
  `m` in 2–12): it collects the powers `n ^ k` in `e`, adds `Nat.pow_mod` and
  `n ≤ n ^ k` for each, splits on the residue `n % m` and calls `omega` with
  the powers as atoms. Nothing in it refers to 6 or to `n³ − n`.
* `induction_cases_pred` applies to universal statements containing `- 1`.
* Prototyped by hand in Lean first (both accepted on the first try), then
  generalised; unit tests check the scripts are derived from the shape and
  that the strategies do not fire on other shapes.
* `conj:div-six`: `induction_simp_omega` failed, `residue_cases_omega`
  accepted. `conj:sum-range-closed`: `induction_simp_omega` and `simp_omega`
  failed, `induction_cases_pred` accepted. Axioms `propext`, `Quot.sound`.
* Demo: 21 verified / 3 refuted / 0 inconclusive; 74 nodes, 113 edges;
  integrity OK; audit 11/11; wall time ≈ 14.5 min.
* Benchmark: 11/11 formalised, 9 verified, 2 refuted, 0 inconclusive
  (274 s). This needed a wiring fix: the benchmark used to pass no formula
  body to proof search.
* An integration test failed once in `Verifier::new` (CLI spawn) and passed
  on re-run; the exact error was not captured. A bounded retry was added; two
  further full runs passed (51 unit + 10 integration).
* Honest reading: both results are classical. The point is that the system
  now has generic tools for divisibility-by-residues and truncated
  subtraction, which earlier made these cases inconclusive.

## AA. Integer-sequence discovery through a shared research loop

* Refactor: the graph pipeline was generalised into `research::Candidate` +
  `pipeline::run_candidates`, so the rules for `formally_verified` and
  `refuted` exist once for every data-driven domain. The graph run after the
  refactor reproduces the previous results exactly (9 verified, 2 refuted;
  `odd ≤ 2·edges` still closed in round 2 from the same two lemmas).
* Discovery: exhaustive search of integer relations (coefficients −6…6, at
  most four of ten invariants, smallest ℓ¹ per support, minimal supports
  only) vanishing on `n = 0…5`. Output, unedited:

| Discovered relation | Validation `n ≤ 100` | Kernel |
|---|---|---|
| `2·Σi + n = n²` | no counterexample | verified (rediscovers `thm:sum-first-odds`) |
| `Σ2ⁱ + 1 = 2ⁿ` | no counterexample | verified |
| `Σi + 3·Σi² + n² = n³` | no counterexample | verified |
| `3·Σi + 3·Σi² + n = n³` | no counterexample | verified |
| `6·Σi² + 3n² = 2n³ + n` | no counterexample | verified |
| `4·Σi³ + 2n³ = n⁴ + n²` | no counterexample | verified |

* Every proof is the same generic script (`seq_induction_lists`): induction,
  one unfolding step of every `List.range` sum, product expansion, `omega`.
  Prototyped by hand in Lean first; axioms `propext`, `Quot.sound`.
* No sequence candidate was refuted. The training window was not weakened to
  manufacture refutations.
* Honest reading: all six are classical identities (Nicomachus, sum of
  squares, geometric series, telescoping). What is new for ATHANOR is that
  the statements come from data rather than from templates.
* Demo: 27 verified / 3 refuted / 0 inconclusive; 86 nodes, 127 edges;
  integrity OK; audit 11/11; wall time ≈ 14 min. Benchmark not re-run: the
  numeric proof path is unchanged.
* Tests: 55 unit + 11 integration; clippy/rustfmt clean.
