# Contributing to ATHANOR

ATHANOR is research software with a trust boundary. Contributions are welcome
if they preserve these rules.

## Non-negotiable invariants

1. **The kernel is the only authority.** Verification means: generated source
   compiles and `#print axioms` reports only policy-approved axioms.
2. **No fabricated evidence.** Generated sources must not contain `sorry`,
   `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by` or `extern`.
   Do not weaken the verifier to accept them.
3. **No silent downgrades.** Illegal status transitions fail loudly. Change the
   Lean model first, prove its invariants, then update the Rust mirror and the
   parity test.
4. **Negative results are results.** Inconclusive and refuted outcomes must be
   preserved in reports.
5. **Bounded means bounded.** Never present bounded search as universal proof.
6. **No novelty claims** without a separate literature review.

## Workflow

```bash
lake build
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo run --release -- demo --dir artifacts/knowledge --artifacts artifacts --lean-root .
cargo run --release -- bench --out benchmarks --lean-root .
```

CI runs the same sequence. A documented drop in verified/refuted counts is a
regression.

## Adding a generator or strategy

- Generators live in `conjecture.rs`, must emit a structured candidate with a
  rationale and a Lean statement, and need a unit test of their data check.
- Proof strategies live in `archimedes.rs` and must be generic tactic scripts,
  never keyed to a particular theorem statement.
- Every attempt is recorded with diagnostics; do not filter failures out.

## Style

- Rust 2021; the orchestrator prefers zero external crates (offline
  reproducibility).
- Lean targets core + Std only; no Mathlib assumptions.
- Documentation must distinguish IMPLEMENTED / COMPILED / FORMALLY VERIFIED /
  TESTED / PARTIAL / BLOCKED, and never conflate them.
