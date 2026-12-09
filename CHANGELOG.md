# Changelog

## [0.3.1] — 2026-12-09

### Verification hardening
- The axiom report must match the theorem’s **fully qualified** name exactly.
- **Exactly one** axiom report is required. A proof script that prints a
  plausible forged report now yields “ambiguous axiom report” and is rejected.
- The number of reports found is recorded in every verification record.

### Robustness
- JSON parsing enforces a maximum nesting depth (256), preventing stack
  exhaustion from hostile imports.
- Lemma applicability now uses **structural subterm matching** over the formula
  AST, independent of printed variable names, with the old substring check as
  a fallback for string-only statements.

### Tests
- 43 unit + 6 integration tests; forged-report and deep-nesting cases added.

## [0.3.0] — 2026-12-09

### Lemma-aware proof assembly (M5)
- ARCHIMEDES can inline a previously verified universal lemma as a local
  `have`, rewrite with it and discharge the goal; the inlined proof is
  recompiled inside the candidate, so the trust boundary is unchanged.
- Winning lemma strategies record `used_lemmas`; the pipeline adds a
  `depends_on` edge to the lemma node.
- New candidate `conj:square-expansion-corollary` is proved in one attempt by
  the verified binomial-square lemma.
- Added a coarse goal-shape classifier (`closed`, `existential`,
  `universal_linear`, `universal_nonlinear`) that prunes inapplicable tactics
  before the kernel is invoked.

### Repository
- Added a simple SVG/PNG banner and square mark under `assets/`; the README
  title links to the repository and shows the banner.

### Fixed
- Hint order is now honoured exactly (previous implementation grouped hinted
  strategies by vector position, not by hint order).

## [0.2.0] — 2026-12-09

### Adaptive proof search (M4/M10)
- JANUS statistics are persisted (`benchmarks/strategy_stats.json`) and used to
  order the ARCHIMEDES portfolio: generator hints first, then strategies ranked
  by empirical success rate and mean cost. Ordering changes only search cost,
  never verdicts.
- Added `athanor janus` to inspect statistics and the recommended order.

### Falsification (M3)
- Added a deterministic randomized ERIS stage (5 000 samples, seeded from the
  conjecture id) whenever the exhaustive window has at least 500 instances.
  Witnesses still require a kernel-checked certificate.

### Trusted core
- Added `Athanor.Examples.div_six_below_200`: kernel-checked finite check of
  the open conjecture `6 ∣ n³ − n` for n < 200 (axiom `propext`), linked to the
  conjecture with an explicit `supports` edge and a note that the universal
  statement remains unproven.

## [0.1.0] — 2026-12-09 (M0/M1)

### Trusted core (Lean 4.36.0)
- Ten-status epistemic model; validated transitions; kernel-proved invariants
  (no experimental→verified shortcut, verification requires an attempt,
  refutation is terminal).
- Shared term/formula language; three-valued evaluator `evalB`; proved
  `evalB_correct` (true ⇒ holds, false ⇒ refuted); unbounded quantifiers
  return `none`.
- Executable primality test proved equivalent to `IsPrime`.
- Foundational verified theorems: odd-sum identity, 41 prime, 1681 composite,
  Euler polynomial fails at 40, bounded-window lifting.
- Trust policy module and JSON CLI (`epistemic-table`, `axiom-policy`, `info`).

### Orchestrator (Rust, zero external crates)
- Dependency-free JSON with parser/writer and tests.
- Persistent knowledge graph: atomic writes, audit journal, revisions,
  dependency queries, duplicate and cycle detection, integrity checks,
  export/import.
- Lean verification service: banned-token scan, kernel invocation with
  timeout, `#print axioms` parsing, policy enforcement, artifact provenance.
- PROMETHEUS: six deterministic generators.
- ERIS: exhaustive/random search, shrinking, traces, kernel-checkable
  counterexample certificates.
- ARCHIMEDES: bounded tactic portfolio with per-attempt records and
  kernel-checked proof minimisation.
- DAEDALUS: four exact experiments with seeds and environment capture.
- JANUS: strategy statistics, ranking, regression detection.
- HERMES: Markdown/JSON reports bound to artifacts.
- End-to-end pipeline and CLI (`demo`, `bench`, `status`, `query`,
  `integrity`, `export`, `import`, `seed`, `info`).

### Benchmarks
- Versioned 8-problem suite (provable/refutable/open), metrics, regression
  gate.

### Fixed
- σ(n) odd iff n is a square **or twice a square** — the earlier hypothesis
  was refuted by the suite itself.
- Proof-artifact presence enforced at verification time.
- Lean↔Rust transition-table parity test added.
