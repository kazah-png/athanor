# Roadmap

Status legend: **DONE** (this build), **PARTIAL**, **PLANNED**, **BLOCKED**
(dependency unavailable in this environment).

## M0 — Trusted formal core — DONE
- Objective: kernel-checked epistemic state machine and evaluator semantics.
- Foundations: inductive statuses, transition relation, `Nat` arithmetic.
- Engineering: Lake project; CLI emitting the table and policy.
- Verification obligations: no experimental→verified shortcut; verification
  requires an attempt; refutation terminal; `evalB_correct`.
- Evaluation: `lake build`; kernel `#print axioms`.
- Failure: any `sorry` in the core or an unproved invariant.

## M1 — Mathematical knowledge graph — DONE
- Objective: persistent, versioned, queryable knowledge with integrity.
- Foundations: typed statements, dependencies, axiom exposure.
- Engineering: JSON store, revisions, audit journal, queries, export/import.
- Verification obligations: Lean↔Rust transition parity; store invariants.
- Evaluation: integration tests (persistence, cycles, illegal transitions).
- Failure: silent corruption, dangling edges, history rewriting.

## M2 — Automated conjecture generation — DONE (templates + data-driven graph and sequence discovery)
- Objective: deterministic, data-driven candidates with rationales.
- Foundations: finite differences, enumeration, divisibility, generalisation.
- Engineering: six generators; structured `Conjecture` records.
- Verification obligations: proposals are not claims; formalisation check
  gates downstream stages.
- Evaluation: data-check tests; formalisation rate.
- Failure: candidates without rationale or Lean statement.
- Richer pattern mining: PLANNED.

## M3 — Counterexample discovery — DONE (finite domains)
- Objective: independent falsification with reproducible witnesses.
- Foundations: exact evaluation, shrinking.
- Engineering: exhaustive/random search, traces, seeds, certificates.
- Verification obligations: `evalB_correct`; certificate must be accepted.
- Evaluation: Euler polynomial refuted at n = 40 with kernel certificate.
- Failure: claiming refutation without an accepted certificate.
- Symbolic evaluation: PLANNED.

## M4 — Proof-search orchestration — DONE (fixed portfolio)
- Objective: bounded, auditable tactic portfolio with attempt records.
- Foundations: introduction, linear arithmetic, normalisation, induction.
- Engineering: strategy ordering, minimisation, per-attempt provenance.
- Verification obligations: every accepted proof comes from the kernel.
- Evaluation: benchmark verified count and cost.
- Failure: a strategy keyed to a specific theorem statement.
- Learned ranking: PARTIAL — JANUS statistics now order the portfolio
  (hints first, then empirical success/cost); strategy *synthesis* remains
  PLANNED.

## M5 — Lemma synthesis — PARTIAL (assembly + discovered-lemma reuse in graph theory)
- Objective: discover and prove intermediate lemmas later proofs can use.
- Foundations: algebraic identities, proof-need analysis.
- Engineering: lemma candidates as first-class nodes with support edges.
- Verification obligations: each lemma kernel-checked independently.
- Evaluation: reduction in attempts/script length given a lemma.
- Failure: lemmas inserted without re-verification.
- Current state: verified lemmas are persisted in the graph, reloaded at the
  start of each run, inlined as local `have`s, recompiled with the candidate,
  and recorded as `depends_on` edges; a new corollary is proved in one attempt
  this way, including from a fresh process via `athanor prove`. Lemma *selection* is a heuristic over rendered
  left-hand sides; general proof restructuring remains PLANNED.

## M6 — Scientific computational experimentation — DONE (four experiments)
- Objective: reproducible exact-arithmetic experiments with environment
  capture.
- Foundations: number theory, combinatorics, graphs, discrete dynamics.
- Engineering: DAEDALUS suite (odd sums, σ parity, Collatz, handshake).
- Verification obligations: experiments never certify; evidence is labelled.
- Evaluation: determinism tests; recorded seeds and versions.
- Failure: floating point presented as exact proof.
- Julia numerical backends: BLOCKED (Julia not installed).

## M7 — External AI model integration — PARTIAL
- Objective: provider-independent assistance for proposals and error analysis.
- Foundations: capability declarations, request/response logging, budgets.
- Engineering: Python adapter with deterministic local fallback.
- Verification obligations: model output is untrusted; kernel gate unchanged.
- Evaluation: offline operation must remain fully functional.
- Failure: any path where model output bypasses verification.
- No provider configured in this environment.

## M8 — Multi-agent research — PLANNED
- Objective: specialised conjecture/proof/critique roles sharing one graph.
- Foundations: structured agent I/O, critique protocol.
- Engineering: coordinator, critical-review agent, budgets.
- Verification obligations: critique cannot upgrade statuses.
- Evaluation: ablations against the single-process pipeline.
- Failure: fragile orchestration before single-process maturity.

## M9 — Automated theory construction — PLANNED
- Objective: propose definitions and structures, not only statements.
- Foundations: definitional packages, consistency checks.
- Engineering: definition synthesis, dependency-aware formalisation.
- Verification obligations: new definitions must elaborate; no new axioms.
- Evaluation: reuse of synthesised definitions across domains.
- Failure: definition inflation without downstream use.

## M10 — Self-improving research strategies — PARTIAL
- Objective: propose and evaluate new tactics/heuristics under control.
- Foundations: benchmark-driven selection, regression detection.
- Engineering: JANUS global + per-shape statistics, proposal queue,
  revertible changes.
- Verification obligations: no trusted-core modification without review,
  compilation, tests, benchmarks and explicit acceptance.
- Evaluation: before/after benchmarks with a regression gate.
- Failure: uncontrolled self-modification.

## M11 — Cross-domain discovery — STARTED (graph theory: formalised library + conjecture loop)
- Objective: transfer patterns between number theory, combinatorics, algebra
  and graphs.
- Foundations: analogy operators over structures and invariants.
- Engineering: cross-domain retrieval over the graph.
- Verification obligations: each transferred claim independently checked.
- Evaluation: verified cross-domain conjectures per budget.
- Failure: analogy presented as evidence.

## M12 — Reproducible autonomous research laboratory — PLANNED
- Objective: long-running, auditable, signed research campaigns.
- Foundations: provenance, artifact signing, campaign scheduling.
- Engineering: verification CI, artifact store, dashboards.
- Verification obligations: end-to-end replay from seeds and parameters.
- Evaluation: independent reproduction of published artifacts.
- Failure: unreproducible results presented as findings.

