# Changelog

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
