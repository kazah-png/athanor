# Architecture

```
                    ┌───────────────────────────────────────────────┐
                    │            TRUSTED CORE (Lean 4)             │
                    │  Epistemic model · Signature · Formula       │
                    │  evalB soundness · Trust policy · CLI        │
                    └──────────────▲───────────────────────────────┘
                                   │ kernel verdicts + axioms
 ┌─────────────────────────────────┴──────────────────────────────┐
 │                     ORCHESTRATOR (Rust)                        │
 │                                                                │
 │  PROMETHEUS ──► ERIS ──► ARCHIMEDES ──► Lean verifier          │
 │   generators    bounded     tactic        token scan,          │
 │                 search      portfolio     compile, #print      │
 │                                                                │
 │  DAEDALUS (experiments)      JANUS (strategy statistics)       │
 │  NOOSPHERE (persistent graph + audit journal)                  │
 │  HERMES (Markdown/JSON reports bound to artifacts)             │
 └────────────────────────────────────────────────────────────────┘
```

## Flow of a single conjecture

1. **Generation (PROMETHEUS).** A deterministic generator consumes data
   (finite differences, enumerations, sweeps) and emits a structured candidate:
   human statement, Lean statement, rationale, evaluable body, search window.
2. **Formalisation check (knowledge compiler).** The Lean statement is
   elaborated as a `Prop` (`def claim_x : Prop := …`). Failure stops the
   pipeline with status `proposed` / outcome `unformalized`.
3. **Legal transitions.** `proposed → formalized → under_investigation`,
   validated by the store against the table mirrored from Lean.
4. **Falsification (ERIS).** Exhaustive search over the recorded window
   (default cap 3M instances), deterministic random sampling, shrinking and a
   trace. A violation produces a witness environment.
5. **Certificate.** The witness is turned into a Lean goal
   `evalB <formula> <environment> = some false` and compiled. Because
   `evalB_correct` is a theorem, kernel acceptance makes the counterexample
   mathematical; rejection downgrades the outcome to `inconclusive`.
6. **Proof search (ARCHIMEDES).** The persistent lemma library is reloaded
   from the graph first. Only if no counterexample was found:
   introduction, linear arithmetic, simplification, algebraic normalisation,
   structural induction, and small existential witnesses. Hints come first,
   then strategies ordered by persisted JANUS statistics (success rate, mean
   cost). Lemmas are selected by first-order pattern matching over the formula
   AST, so binder names and variable indices do not matter. Every attempt is
   recorded with strategy, duration, diagnostics and axioms; ordering never
   changes a verdict.
7. **Verification (Lean).** The winning script is compiled by the kernel; the
   axiom report must be present and within policy. Only then does the store
   allow `formally_verified`, which also requires a proof artifact.
8. **Knowledge.** The node, proof artifact, counterexample, revision chain and
   edges (ProvenBy, DerivedFrom, Refutes, UsesDefinition, EquivalentTo) are
   persisted atomically; an append-only JSONL journal records every action.
9. **Reporting (HERMES/JANUS).** Markdown and JSON reports are generated from
   the graph only; JANUS aggregates strategy statistics and detects
   regressions.

## Persistence

`artifacts/knowledge/graph.json` is a versioned document; `events.jsonl` is the
append-only audit journal. Writes go to a temporary file and are renamed, so a
crash cannot leave a half-written graph. Integrity checking covers duplicate
ids, dangling edges, denormalised dependency mismatches, illegal or broken
revision chains, verification without artifacts, dependency cycles and
duplicate statements.

## Why these dependencies

* Lean core + Std only: no Mathlib download, fast reproducible builds, and no
  hidden axioms beyond the declared policy.
* Zero Rust crates: the artifact format and parser are auditable and buildable
  offline. The cost is a small hand-written JSON implementation, covered by
  unit tests.
* Windows/Linux agnostic: process spawning, path handling and timestamps are
  implemented without platform-specific crates.

## Extension points

* **New data-driven domain:** implement `research::Candidate` (Lean statement,
  falsification, kernel certificate, shape-derived strategies, fact scope).
  The pipeline's `run_candidates` then applies the shared epistemic rules,
  dependency minimisation, discovered-lemma reuse and the second proof round.
  `graphs.rs` and `sequences.rs` are the two current implementations.
* `Conjecture` generators (add a module function plus a test).
* Tactic strategies (generic scripts only).
* Search spaces and shrinking policies.
* Alternative verifier backends must preserve the four acceptance conditions.
