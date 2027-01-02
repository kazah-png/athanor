# Changelog

## [Unreleased]

### Check existing figure sets without publication
- Add `--check` to validate the captured snapshot, render in memory and compare
  the four existing SVG byte streams. Require regular final entries and exact
  sizes before reading; recheck every file, input and resolved directory before
  reporting success. Read-only figures are accepted; missing or changed files
  fail without creating directories, staging or replacing any file.
- Three offline regressions (37 total) cover exact read-only files, missing,
  different and linked files, and a mutation during a later read. Historical
  figures and research components are unchanged.

### Count sparse outcome inventories once
- Accumulate domain totals, global status totals and only observed
  domain/status pairs in one pass over recorded conjectures. Render
  nonempty segments in the existing global style order; retain row
  ordering, zero-count standard legend entries and geometry.
- Two offline reporting regressions (34 total) check 768 distinct
  domains/statuses, repeated and missing domains, ties, global counts,
  byte-stable shuffled inventory and one lookup per recorded conjecture.
  A local comparison against the preceding renderer yielded identical
  bytes for 128 seeded snapshots and a disjoint 2,000-domain/status case.
  No historical figure, research engine, proof or workflow definition changed.

### Check staged figure identities before each replacement
- Anchor temporary creation to the initially resolved output directory.
  Use exclusive staging files, record their opened identities before
  writing, check complete byte extents and preserve ordinary permissions.
- Recheck source, directory, staged file and destination observations
  before publication and each rename. Stable directory aliases work, but
  detected retargeting or replacement fails; late failures report the
  names already published. Cleanup does not recursively remove foreign
  staging directories or substituted entries. These are best-effort
  observations, not a path lease or multi-file transaction.
- Three new inert publication regressions (32 total) cover replaced or
  missing staging entries, output-directory alias changes and changes
  between renames. Historical figures, research, proofs and CI
  definitions are unchanged.

### Keep figure publication tied to the captured input
- Require a regular final input entry, open read-only with nonblocking
  and no-follow flags where available, and compare the file descriptor
  and named source before accepting the exact observed byte extent.
  Growth, truncation and detected source replacement fail closed.
- Carry the captured source metadata through rendering and check it
  again before output-directory creation and after all SVGs are staged.
  This is a best-effort metadata observation, not an atomic snapshot,
  integrity guarantee or a multi-file transaction.
- Four snapshot-only regressions (29 total) cover partial reads and EOF,
  directory/link/FIFO rejection, replacement and mutation during reads,
  and input changes before or during staging. Historical figures,
  research, proofs and CI definitions are unchanged.

### Stage and preflight all four SVG reports before replacement
- Reject nonregular, read-only and input-aliasing destinations before
  writing the reports. Stage every validated SVG in a private directory
  on the destination filesystem, retain ordinary mode bits of existing
  targets, and recheck the complete destination inventory before replacing.
- A failed staging write or detected destination change leaves existing
  figures untouched; individual atomic replacements are not a four-file
  transaction. A late rename error reports already published names and
  cleans remaining stages where possible.
- Three snapshot-only regressions (25 total) exercise late write/short
  write, changes during staging, directory/symlink/read-only/input aliases,
  ordinary modes and partial publication. No historical figure, research,
  proof or CI definition changed.


### Wrap the counterexample facts panel without losing labels
- Apply bounded-width wrapping to every fact, including long unbroken
  tokens, statement text, invariants, condition, axiom and phase labels.
  Extend the canvas vertically; retain the full field in an accessible
  SVG group when its visible text is split across lines.
- Fit oversized geometry captions within the drawing panel while keeping
  their exact recorded counts in the title and accessible label.
- Two new snapshot-only regressions (22 total) check panel bounds,
  complete escaped labels, large counts, Unicode, and deterministic
  four-figure CLI output. No historical figure, research or proof changed.


### Keep compact reporting labels within their panels
- Fit long status chips, domain names, legend items and dependency-node
  labels with middle ellipsis, using conservative approximate advances
  for wide glyphs. Preserve complete labels in escaped SVG titles and
  accessible names rather than altering the recorded data.
- Keep exact domain/status/count titles on outcome segments, but omit a
  numeric overlay when its segment cannot accommodate the text. Narrow
  bars keep their proportional width, totals and legend counts.
- Three new snapshot-only regressions (20 total) reproduce overflowing
  chips, overlapping narrow bar labels and long dependency labels,
  including Unicode and XML escaping. The historical figures, research
  code, proof results and CI definitions are unchanged.

### Reject ambiguous reporting snapshots before replacing figures
- Validate the node and edge inventory, including distinct IDs, typed
  status/domain fields and recorded check/attempt shapes. Reject duplicate
  JSON keys and nonfinite numbers rather than silently counting altered data.
  Unknown string statuses, absent domains and panel-specific diagnostics
  for cycles, missing endpoints and malformed witness geometry remain.
- Generate, UTF-8 encode and XML-parse all four SVGs before creating the
  output directory or replacing any report. Invalid input returns a CLI
  diagnostic instead of a traceback or a partial/misleading set of figures.
  This check does not provide transactional filesystem writes or recheck
  the proofs.
- Two new CLI regressions (17 reporting tests total) cover 31 malformed
  snapshots, preserved prior outputs, and valid partial count records.
  No researcher, proof, historical output or workflow changes.

### Counterexample panels preserve recorded geometry
- Require unambiguous node IDs and a refuted graph conjecture together with
  the recorded verified certificate before rendering a witness. Validate the
  integer vertex count, exact edge pairs and endpoint ranges without
  rechecking the proof. Malformed records now yield a diagnostic or allow
  another valid recorded witness to be selected deterministically.
- Keep counts and certificate labels while omitting drawings beyond the
  simple panel limits, including repeated nonloop edges. Do not allocate a
  position array for an arbitrary recorded vertex count or infer training
  size from a witness. Correct the vertex/edge plural labels.
- Five added snapshot-only reporting regressions (fifteen total) cover 17
  malformed geometry variants, duplicate IDs, wrong target kinds/domains,
  deterministic selection, large or ambiguous drawings and complete
  four-figure CLI output. No proof, researcher, historical figure or workflow
  changes; no research run required.

### Dependency diagrams reflect recorded status
- Label and colour nodes by recorded status and trusted-file provenance;
  open or unknown conjectures and unmarked library nodes no longer appear
  as kernel-verified or hand-written by inference. Axioms retain their
  actual recorded identifier.
- Detect duplicate IDs, missing reachable endpoints and cyclic dependency
  records, rendering explicit diagnostic panels rather than silently
  dropping edges or failing recursive layout. Stable iterative longest-path
  layering handles deep chains and shared dependencies.
- Five new synthetic reporting regressions (ten total) pass on Python
  3.12; three of the new checks fail against the previous renderer.
  Only the reporting script and its tests/documentation changed;
  no research run, proof verification or historical figure regeneration.


### Reporting partial snapshots faithfully
- Render each recorded epistemic status separately, including unfinished
  runs, and count missing/empty domains under unknown. Legends grow rather
  than silently dropping statuses; empty panels no longer fail to render.
- Report trusted-file node counts instead of inferring an audit pass from
  that count, and require a recorded verified certificate before illustrating
  a refutation. Stable dependency-edge serialization and XML title escaping.
- Five standalone reporting regressions, with synthetic snapshots and
  different process hash seeds, pass on Python 3.12. The previous renderer
  fails all five. CI runs these separately; the trusted core, research
  pipeline, proofs and historical demo artifacts are unchanged.

### Integer-sequence discovery and a shared research loop
- `research.rs`: `Candidate` trait and shared `Fact`/`fact_script`/portfolio.
  The graph-specific loop in `pipeline.rs` was replaced by a single generic
  `run_candidates` (formalise → falsify → certify or prove → minimise →
  lemma reuse → round 2). Graph results are unchanged.
- `sequences.rs`: ten invariants of `n` (`Σi`, `Σi²`, `Σi³`, `Σ2ⁱ`, `2ⁿ`,
  `n⁴…n`, `1`). PROMETHEUS searches integer relations with coefficients in
  −6…6 over at most four invariants that vanish on every `n ≤ 5`, keeps only
  minimal supports and writes them without subtraction. ERIS checks
  `n ≤ 100` exactly. ARCHIMEDES adds a generic `List.range` induction.
- Result: 6 relations discovered, 6 survive validation, 6 kernel-verified
  (2 Lean checks each). `2·Σi + n = n²` is linked `EquivalentTo` the seeded
  `thm:sum-first-odds` (rediscovery). Demo: 27 verified / 3 refuted /
  0 inconclusive; 86 nodes, 127 edges.
- Figures regenerated; the renderer reads the nested ERIS witness record.
- Tests: 55 unit + 11 integration.

### Visual overview
- `scripts/render_figures.py` (standard library only) renders four SVG
  figures from a persisted knowledge graph: pipeline with real counts,
  outcomes by domain, graph-theory dependency DAG, and a refuting
  counterexample with its certificate. Every number and label is read from
  `graph.json`. Figures for the current demo are in `assets/figures/` and
  embedded in the README.

### Shape-derived proof strategies (number theory)
- `residue_cases_omega`, built from the formula AST for `∀ n, m ∣ e(n)` with
  a literal modulus 2–12: `Nat.dvd_of_mod_eq_zero`, `Nat.pow_mod` and
  `n ≤ n ^ k` for every power, split on `n % m`, `omega` per case.
- `induction_cases_pred`, for universal statements with `- 1`: induction plus
  a predecessor split so the step goal is subtraction-free.
- Both are placed right after generator hints so the attempt budget cannot
  starve them.
- Result: `6 ∣ n³ − n` and `2·Σ range n = n(n−1)`, inconclusive since the
  first runs, are now kernel-verified (axioms `propext`, `Quot.sound`).
  Demo: 21 verified / 3 refuted / 0 inconclusive. Benchmark: 9 verified /
  2 refuted / 0 inconclusive.

### Fixes
- The benchmark passed no formula body to proof search, so structure-derived
  strategies could never fire there; it now passes the problem's body.
- Bounded retry when spawning the trusted CLI to read the axiom policy
  (intermittent spawn failure seen once in parallel integration tests).
- Tests: 51 unit + 10 integration.

### Discovered intermediate lemmas (graph theory)
- New generic strategy: induction on the number of vertices, unfolding the
  recursive invariant definitions and closing each indicator case by `omega`.
- Verified graph conjectures become reusable **discovered lemmas**: they are
  inlined with their accepted proof (`have L : … := by …`) and re-checked by
  the kernel inside every proof that uses them; facts are reloaded after each
  verification.
- Second proof round for conjectures left inconclusive, trying only scripts
  not attempted before.
- Result: all 9 graph conjectures that survive falsification are verified.
  `odd count ≤ 2·edges` is proved in round 2 from two lemmas the system
  proved itself (`odd count ≤ degree sum` by induction, `degree sum =
  2·edges`). Demo total: 19 verified / 3 refuted / 2 inconclusive; 72 nodes,
  109 edges; integrity OK; audit 11/11.
- Tests: 49 unit + 10 integration.

## [0.9.0] — 2026-12-11

### Graph-theory research loop (`graphs.rs`)
- PROMETHEUS: five invariants (vertices, edges, degree sum, odd-degree count,
  loops), each with a Rust evaluator and a Lean term; four relation templates
  (`even`, `= 2·`, `≤`, `≤ 2·`). A candidate is the strongest template per
  invariant pair that holds on every graph of a training window
  (≤ 2 vertices, ≤ 2 edges; 25 edge lists). 11 candidates.
- ERIS: exhaustive validation window (≤ 4 vertices, ≤ 4 edges; 77,633 edge
  lists, containing the training window) then 20,000 seeded random graphs up
  to 8 vertices / 12 edges. Witnesses become kernel certificates
  (`¬ ∀ …` by instantiation + `decide`).
- ARCHIMEDES: generic portfolio — `omega`, each audited library fact as a
  hypothesis, all facts — followed by **dependency minimisation** (drop a fact,
  re-verify). Facts are read from the knowledge graph (`graph_fact_args`).
- Rediscovered statements are linked `EquivalentTo` the existing node.

### Lean library
- `loopCount`, `oddCount`; hand-written lemmas `oddCount_parity` and
  `loopCount_le_length` (documented as such).

### Results
- Graph run: 6 verified, 2 refuted (1 vertex, 3 loops), 3 inconclusive.
- Demo total: 16 verified / 3 refuted / 5 inconclusive; audit 11/11;
  69 nodes, 101 edges; integrity OK. Demo wall time ≈ 10 min.
- The foundation audit caught a wrong hand-recorded axiom set
  (`loopCount_le_length` does not use `Classical.choice`); fixed.

### Tests
- 48 unit + 10 integration tests.

## [0.8.0] — 2026-12-11

### Graph theory (first formalisation)
- `Athanor/Graph/EdgeList.lean`: multigraphs as edge lists, `degree`,
  `degreeSum`, `WellFormed` and its executable check.
- Kernel-verified: the **handshake lemma** (`degreeSum g n = 2 * g.length`),
  the evenness of the degree sum, and correctness of `wellFormedB`.
  Lean core only; axioms `propext`, `Classical.choice`, `Quot.sound`.
- Seeded in the knowledge graph (3 definitions, 3 theorems, domain
  `graph_theory`) with `UsesDefinition` / `DependsOn` edges.

### Foundation audit
- New `athanor audit`: every seeded trusted-library theorem is re-checked by
  the kernel — registered statement must be the type of the proof, and the
  axiom report must equal the registered set. Runs inside every demo and in CI.
- Result: 9/9 consistent. Integration tests show a strengthened statement and
  a hidden `Classical.choice` are both detected.

### Tests
- 45 unit + 9 integration tests.

## [0.7.0] — 2026-12-10

### Shape-specific strategy learning
- JANUS now records every observation both globally and per goal shape
  (`<shape>/<strategy>`); ARCHIMEDES consults the shape-specific prior first.
- `athanor janus` reports `recommended_by_shape`.

### Benchmark coverage
- Suite expanded to **11 problems**: parity dichotomy, two-variable binomial,
  and the open closed-form sum are now measured.
- Result: 11/11 formalised, 7 verified, 2 refuted, 2 inconclusive (178.8 s).

### Tooling
- `athanor query lemmas` lists the persistent lemma library.

## [0.6.0] — 2026-12-10

### New candidates and matching
- Added a two-variable binomial theorem `(a+b)² = a²+2ab+b²`, proved by the
  new `ring_norm_omega_all` strategy (introduces all binders and normalises
  with associativity/commutativity before `omega`).
- Added a parity dichotomy `∀ n, n % 2 = 0 ∨ n % 2 = 1`, proved by `omega`.
- Added a swapped-variable binomial corollary `(x+y)² = y²+2yx+x²`, proved in
  one attempt by two-variable structural matching against the `a,b` lemma.
- Lemma injection now introduces all binders and rewrites modulo AC.
- Added the open candidate `2·Σ = n(n−1)`; the portfolio cannot prove it and it
  is recorded as **inconclusive** (no counterexample in the data window).

### Results
- Demo: **10 kernel-verified, 1 refuted, 2 inconclusive**, integrity OK.

## [0.5.0] — 2026-12-09

### Lemma matching by unification
- Applicability now uses first-order pattern matching over the AST: lemma
  variables may bind to arbitrary target subterms, consistently and regardless
  of printed binder names.
- Demonstrated end-to-end by `conj:square-expansion-renamed` (binder `m`),
  proved in one attempt by the lemma stated with binder `n`.

### New verified domain
- Added `conj:list-sum-bound`: `∀ n, (List.range n).sum ≤ n * n`, proved by
  induction and kernel-accepted (combinatorics/list algebra).
- The demo now reports **7 kernel-verified** candidates, 1 refuted, 1
  inconclusive.

## [0.4.0] — 2026-12-09

### Persistent lemma library (M5/M12)
- Verified universal statements with recorded proof scripts are reloaded from
  the knowledge graph at the start of every run and are available to the
  lemma-injection strategy, so knowledge accumulates across processes.
- New CLI `athanor prove "<statement>"` loads the persistent lemma library and
  the JANUS prior, searches for a proof, and reports the script, attempts and
  lemma provenance without mutating the graph.

### Robustness
- Lean invocations retry a small number of times on transient Windows
  "access denied" errors (antivirus/indexer races) before reporting a verdict.

### Verified behaviour
- A fresh process proved
  `∀ n, (n+1)² + 1 = n² + 2n + 2` in **one attempt** using the persisted lemma
  `conj:square-expansion` (5 lemmas available).
- Integration test covers extraction of lemmas after store reopen.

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
