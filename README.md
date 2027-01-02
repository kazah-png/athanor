# [ATHANOR — Autonomous Scientific Discovery Engine](https://github.com/kazah-png/athanor)

![ATHANOR — propose, falsify, verify](assets/social-preview.png)

**ATHANOR is research infrastructure, not a chatbot.** It proposes mathematical
conjectures from data, searches for counterexamples, attempts proofs with a
bounded tactic portfolio, and accepts a result *only* when the Lean 4 kernel
accepts the generated proof under an explicit trust policy.

The defining property is a strict separation between three activities that
are usually conflated:

| Activity | Subsystem | Can it establish truth? |
|---|---|---|
| Proposing | PROMETHEUS (conjecture generation) | **No** |
| Testing | ERIS (falsification), DAEDALUS (experiments) | **No** — evidence only |
| Verifying | ARCHIMEDES + the Lean kernel | **Yes, and only this** |

Every knowledge object carries exactly one epistemic status, and status
transitions are validated twice: by a formal state machine in Lean
(`Athanor/Core/Epistemic.lean`) and by a mirror in the orchestrator that is
compared against the Lean table pair-by-pair in an integration test.

## Visual overview

Every figure below is computed from the knowledge graph persisted by a real
`athanor demo` run (`artifacts/knowledge/graph.json`) by
[`scripts/render_figures.py`](scripts/render_figures.py); no number or label
is typed in by hand. Regenerate them after your own run with
`python scripts/render_figures.py`. To compare an existing figure set with the
same captured JSON without creating or replacing files, use
`python scripts/render_figures.py --graph path/to/graph.json --out path/to/figures --check`.
Success requires all four exact SVG byte streams (including read-only files);
missing, mismatched or nonregular files fail. The final metadata observations
are best-effort, not a filesystem lease or proof audit.

The committed figures are historical outputs of the complete demo described
below. When rendering a partial snapshot, the renderer counts every recorded
status separately (including proposed or open results), groups missing
domains as unknown, and produces explicit empty panels if there are no
verified graph results or recorded certified counterexamples. A count of
trusted-file nodes is not an audit verdict. Regenerated dependency diagrams
distinguish recorded verified (teal), trusted-file library (amber), refuted
(coral), and other or unrecorded statuses (gray). Axiom labels retain their
recorded identifier. The CLI rejects ambiguous input inventories (duplicate
JSON keys or node IDs, malformed node/edge fields and invalid recorded check
lists) before rendering. It also checks that all four generated SVGs are
valid UTF-8 XML before replacing reports. Invalid input leaves existing
figures unchanged. The input must be a regular file, not a final symlink,
directory or stream. The reader opens it with nonblocking/no-follow flags
where available, checks the opened identity and observed byte extent and
rejects detected changes before/during reading. The same source observation
is checked again before creating the output directory and after staging, so
a changed input does not silently yield reports for an earlier capture. These
are best-effort metadata comparisons, not an atomic snapshot or integrity
guarantee. The renderer preflights all four output paths, rejecting
nonregular/read-only destinations and aliases of the input snapshot, then
stages the complete set in the initially resolved output directory using
exclusive files, checking complete writes and the staged file identities.
The source, output directory, staged entries and destination metadata are
rechecked before publication and again for each replacement. Existing
ordinary permission bits are preserved. Cleanup removes only recognized
staging entries where possible; substituted directories or foreign files
may leave temporary entries behind. These checks do not acquire a path
lease. Each replacement is atomic individually, not a multi-file
transaction: if a later check or rename fails, the diagnostic identifies
the figures already replaced. Missing reachable endpoints and cycles produce diagnostic
panels instead of silently drawing an incomplete DAG; long dependency chains
are layered iteratively. Compact status chips, legends, domain names and
dependency labels are shortened in the middle when the approximate font
width exceeds their panel. Their complete labels remain in SVG accessible
names and tooltips, with counts retained at the ends. Narrow outcome
segments omit overlapping numeric text; every segment retains its exact
domain, status and count in its SVG title. The counterexample panel
also checks the recorded target/certificate identifiers and integer vertex
and edge data before illustrating the witness. Malformed witness geometry
produces a diagnostic without blocking the other figures. Large or visually
ambiguous witnesses retain their recorded counts and certificate but omit
the small drawing instead of clipping or overlapping graph edges. Long facts
(including unbroken statement tokens, recorded invariants and axiom labels)
wrap within the right panel, extending the figure vertically. Wrapped fields
keep their full displayed label in an accessible SVG group; an oversized
witness-count caption is shortened visually but retains its exact full text.
This is a layout and
record-display check, not a proof or integrity audit. The renderer does not invoke
the research loop or recheck proofs; run
`python3 scripts/test_render_figures.py -v` for its snapshot-only regressions.

**The pipeline.** Five stages, real counts. Only the last one can establish
truth.

![Research pipeline with real counts](assets/figures/pipeline.svg)

**Outcomes.** Each generated conjecture has exactly one epistemic status;
statuses are never merged into a score. The renderer aggregates the recorded
domain/status inventory in a single pass and only visits nonempty row
segments, retaining the same sort order, scale, legend and accessible counts.

![Conjecture outcomes by domain](assets/figures/outcomes.svg)

**Discovered lemmas.** What each kernel-verified graph-theory result depends
on. Teal results were proved by ATHANOR; amber lemmas were written by hand.
`odd ≤ 2·edges` was closed in a second round from two lemmas the system had
proved itself.

![Graph-theory dependency DAG](assets/figures/graph-theory-dag.svg)

**Falsification.** A bound that held on every small training graph,
refuted by a larger one; the refutation counts only because the kernel
accepted the certificate.

![A refuting counterexample](assets/figures/counterexample.svg)

## What actually runs (verified in this workspace)

Real output of `athanor demo` (Lean 4.36.0, 2026-12-14), number-theory part:

| Candidate | Outcome | Evidence |
|---|---|---|
| Σ of first *n* odd numbers = *n*² | `formally_verified` | induction + normalisation + `omega`, kernel-accepted; equivalent to the seeded theorem |
| (n+1)² = n² + 2n + 1 | `formally_verified` | `simp_omega` strategy, kernel-accepted |
| 2·n = n + n | `formally_verified` | `omega`, kernel-accepted |
| n ≤ n² + 1 | `formally_verified` | structural induction, kernel-accepted |
| (n+1)² + 1 = n²+2n+2 | `formally_verified` | proved in one attempt by inlining the verified square lemma |
| Σ range n ≤ n² | `formally_verified` | induction + normalisation, kernel-accepted (combinatorics) |
| (m+1)² + 3 = m²+2m+4 | `formally_verified` | lemma stated with binder `n`, matched structurally, one attempt |
| n % 2 = 0 ∨ n % 2 = 1 | `formally_verified` | `omega`, kernel-accepted |
| (a+b)² = a²+2ab+b² | `formally_verified` | AC normalisation + `omega`, kernel-accepted |
| (x+y)² = y²+2yx+x² | `formally_verified` | two-variable lemma matching, one attempt |
| 2·Σ range n = n(n−1) | `formally_verified` | `induction_cases_pred`: induction + predecessor split removes truncated subtraction, then `omega` |
| n² + n + 41 is prime for all n | `refuted` | witness n = 40; kernel-checked `evalB … = some false` certificate |
| 6 ∣ n³ − n | `formally_verified` | `residue_cases_omega`: `Nat.pow_mod`, split on n mod 6, `omega`; axioms `propext`, `Quot.sound` |

Two data-driven domains run through the same research loop:

* **Graph theory** — 11 invariant relations learned from 25 small graphs:
  9 verified, 2 refuted by a larger validation window (sections X–Y of
  `docs/ENGINEERING_REPORT.md`).
* **Integer sequences** — 6 integer relations discovered from `n ≤ 5`
  (e.g. `4·Σi³ + 2n³ = n⁴ + n²`, `6·Σi² + 3n² = 2n³ + n`, `Σ2ⁱ + 1 = 2ⁿ`):
  exact check up to `n = 100`, all 6 proved by one generic list induction
  (section AA).

Whole demo: **27 verified, 3 refuted, 0 inconclusive**; foundation audit
11/11; integrity OK (86 nodes, 127 edges).

Benchmark suite (`athanor bench`): **11/11 formalised, 9 kernel-verified,
2 kernel-refuted, 0 inconclusive**.

`6 ∣ n³ − n` was inconclusive for a long time; it kept a kernel-checked
*finite* lemma (`div_six_below_200`) as `supports` evidence. The universal
statement was only marked verified once a generic residue strategy produced a
proof the kernel accepted.

These are not scripted displays: the generated Lean files are in
`artifacts/verification/` and every verdict is the result of compiling them.

## Quick start

Prerequisites: [elan/Lean 4](https://lean-lang.org) and a Rust toolchain.

```bash
# Trusted core
lake build

# Orchestrator tests (includes kernel cross-checks)
cargo test

# End-to-end research run
cargo run --release -- demo --dir artifacts/knowledge --lean-root .

# Benchmark suite
cargo run --release -- bench --out benchmarks --lean-root .

# Graph inspection
cargo run --release -- status --dir artifacts/knowledge
cargo run --release -- query related conj:odd-sum-square --dir artifacts/knowledge
cargo run --release -- integrity --dir artifacts/knowledge
cargo run --release -- audit --dir artifacts/knowledge --lean-root .
cargo run --release -- query def-users def:graph-well-formed
cargo run --release -- janus
cargo run --release -- query lemmas
cargo run --release -- prove "∀ n : Nat, (n + 1) * (n + 1) + 1 = n * n + 2 * n + 2"
```

## Trust boundary (the part that matters)

A generated proof is accepted only if all of the following hold
(`rust/orchestrator/src/lean.rs`):

1. the generated source contains **no banned token** — `sorry`, `admit`,
   `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `opaque`;
2. `lean` exits with code 0;
3. `#print axioms` **is present** for the generated theorem;
4. the reported axiom set is a subset of the policy read from the trusted
   Lean CLI (`propext`, `Classical.choice`, `Quot.sound`).

Seeded library theorems are not taken on faith either: `athanor audit` (also
run inside every demo and in CI) asks the kernel to accept
`example : <registered statement> := <proof name>` and compares
`#print axioms` with the registered axiom set.

Rejection reasons are recorded verbatim. A missing axiom report rejects the
proof (silence is not acceptance). The exact source, its FNV-1a label,
duration, exit code, axioms and diagnostics are persisted with the node.

The computational bridge is itself proved: `Athanor.Logic.evalB_correct`
states, in the kernel, that a `true` verdict implies the formula holds and a
`false` verdict implies it fails. Therefore a bounded enumerator can only
confirm instances or produce genuine counterexamples — never prove a universal
statement, because `evalB` returns `none` for unbounded quantifiers.

## Epistemic statuses

`proposed`, `formalized`, `under_investigation`, `experimentally_supported`,
`proof_attempted`, `formally_verified`, `refuted`, `inconclusive`, `open`,
`axiom_dependent`.

Kernel-proved invariants (see `Athanor/Core/Epistemic.lean`):

* experimental support can never transition directly to formal verification;
* an unformalised proposal cannot become verified;
* verification is reachable only from a proof attempt (or re-verification of
  an axiom-dependent theorem);
* refutation is terminal;
* a failed proof search is not a refutation.

The store additionally refuses `formally_verified` without a formal statement
**and** a proof artifact, and integrity checking rejects broken revision
chains, dangling edges, dependency cycles and duplicate statements.

## Repository map

```
Athanor/                    trusted Lean core
  Core/Epistemic.lean       statuses, transition relation, proved invariants
  Core/Signature.lean       typed statements, checked `advance`
  Logic/Formula.lean        term/formula language, evalB, soundness proofs
  Verification/Trust.lean   axiom policy, forbidden tokens, provenance
  Examples/Foundation.lean  genuine theorems (odd sums, 41 prime, 1681 composite)
  Graph/EdgeList.lean       edge-list multigraphs, degrees, handshake lemma, odd-count parity
  CLI.lean                  emits epistemic table + policy as JSON
rust/orchestrator/          PROMETHEUS, ERIS, ARCHIMEDES, DAEDALUS, JANUS, HERMES
python/integrations/        provider-independent AI adapter (deterministic fallback)
benchmarks/                 versioned problem suite and results
docs/                       architecture, epistemics, roadmap, engineering report
scripts/render_figures.py   README figures computed from a persisted knowledge graph
assets/figures/             generated SVG figures
```

## Subsystem status

| Subsystem | Status |
|---|---|
| Lean core: epistemic model + proved invariants | IMPLEMENTED, COMPILED, FORMALLY VERIFIED, TESTED |
| `evalB_correct` (evaluator soundness) | IMPLEMENTED, COMPILED, FORMALLY VERIFIED |
| Graph theory: degrees, handshake lemma, even degree sum | IMPLEMENTED, COMPILED, FORMALLY VERIFIED |
| Graph research loop: invariant conjectures, exhaustive+random falsification, fact-based proofs, minimisation | IMPLEMENTED, TESTED |
| Discovered-lemma reuse: verified conjectures inlined and re-verified, induction strategy, second proof round | IMPLEMENTED, TESTED |
| Shape-derived strategies: residue classes for `m ∣ e(n)`, predecessor induction for truncated subtraction | IMPLEMENTED, TESTED |
| Shared research loop (`Candidate` trait): one implementation of the epistemic rules for every data-driven domain | IMPLEMENTED, TESTED |
| Integer-sequence discovery: minimal-support integer relations from data, exact validation, generic list induction | IMPLEMENTED, TESTED |
| Foundation audit: registry statements/axioms re-checked by the kernel | IMPLEMENTED, TESTED (tampering detected) |
| Knowledge graph: persistence, revisions, queries, integrity | IMPLEMENTED, TESTED |
| Transition-table parity Lean ↔ Rust | IMPLEMENTED, TESTED |
| PROMETHEUS: 13 deterministic generators | IMPLEMENTED, TESTED |
| ERIS: exhaustive/random search, shrinking, Lean certificates | IMPLEMENTED, TESTED (kernel-accepted certificate) |
| ARCHIMEDES: portfolio, minimisation, JANUS-ordered, lemma-aware assembly | IMPLEMENTED, TESTED |
| Lean verifier: token scan, kernel run, axiom policy | IMPLEMENTED, TESTED |
| DAEDALUS: 4 exact experiments with seeds/environment | IMPLEMENTED, TESTED |
| JANUS: global + per-shape statistics, ranking, regression detection | IMPLEMENTED, TESTED |
| HERMES: Markdown + JSON reports bound to artifacts | IMPLEMENTED, TESTED |
| Benchmarks: 11 problems, metrics, regression gate | IMPLEMENTED, EXECUTED |
| AI provider layer | PARTIALLY IMPLEMENTED (no provider configured; deterministic fallback) |
| Julia numerical experiments | BLOCKED (Julia not installed) |
| Prolog relational search | BLOCKED (SWI-Prolog not installed) |
| Lemma synthesis / learned search | PARTIAL (persistent lemma library, lemma-aware assembly, learned ordering; strategy synthesis PLANNED) |
| Multi-agent research | PLANNED (single-process pipeline first) |

## Honest limitations

* No Mathlib. The toolchain provides Lean core + Std only; there is no `ring`,
  `norm_num`, `linarith` or `Nat.Prime`. ATHANOR defines its own primality
  predicate and proves the executable test equivalent to it.
* `omega` is linear; nonlinear goals require explicit normalisation strategies
  or fail (recorded as `inconclusive`).
* The proof portfolio is bounded; its order is adaptive and inapplicable
  tactics are pruned by goal shape, but its strategy set is fixed. Failure is
  never interpreted as falsity.
* Bounded search is bounded; the reports say so explicitly.
* No literature review is performed, so **no novelty is claimed**.
* The FNV-1a artifact label is a change detector, not a cryptographic digest.

## Documentation

* [Architecture](docs/ARCHITECTURE.md)
* [Epistemic model](docs/EPISTEMICS.md)
* [Trust model](docs/TRUST.md)
* [Roadmap M0–M12](docs/ROADMAP.md)
* [Engineering report (this build)](docs/ENGINEERING_REPORT.md)

## License

MIT. See [LICENSE](LICENSE).
