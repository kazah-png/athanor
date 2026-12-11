# Trust model

## Trusted computing base

1. **Lean 4 kernel** (pinned by `lean-toolchain`, currently v4.36.0) and the
   small trusted core under `Athanor/`.
2. **The acceptance procedure** in `rust/orchestrator/src/lean.rs`.
3. **The trust policy**, emitted by the trusted Lean CLI (`axiom-policy`):
   accepted axioms `propext`, `Classical.choice`, `Quot.sound`; banned tokens
   `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`,
   `native_decide`, `opaque`.

Nothing else is trusted. Generators, Eris, Daedalus, JANUS, external models
and the JSON store may be wrong without invalidating a kernel verdict; they can
only fail to produce one.

## Acceptance conditions (all required)

1. banned-token scan of statement and script passes;
2. `lean` exits 0 within the timeout;
3. exactly one `#print axioms` report is present for the theorem’s fully
   qualified name (multiple reports are treated as possible tampering);
4. every reported axiom is in the policy.

Rejections are recorded verbatim. There is no override flag and no fallback
that treats a missing axiom report as success.

## Axiom smuggling

* The policy is read from the same Lean module that carries kernel-proved
  lemmas about it (`sorry_not_trusted`, `propext_trusted`, …).
* Any proof depending on a non-policy axiom is rejected, whatever produced it.
* Axiom nodes in the graph are data, not trust: integrity checking rejects
  nodes that claim to *be* trusted axioms.
* `axiom_dependent` exposes assumptions; it does not launder them.

## Statement integrity

* The theorem statement is generated from the structured conjecture and never
  rewritten to fit a proof. If elaboration fails, the outcome is
  `unformalized`.
* Normalisation is used only for duplicate detection.
* Minimalisation deletes tactic lines only; the statement is fixed and the
  minimised script is re-verified.
* Registry entries for the trusted library (`trusted_file = true`) are audited:
  the kernel must accept `example : <statement> := <proof_name>`, and the
  `#print axioms` report must equal the recorded axiom set. A strengthened
  statement or an under-reported axiom makes the audit fail (integration
  tests cover both). Audit failures are integrity issues in the demo and fail
  the CI step `athanor audit`.

## Provenance

Each verification record stores the exact generated source, its path, an
FNV-1a 64-bit change-detection label (explicitly **not** cryptographic),
duration, exit code, diagnostics, the Lean version string and the policy
source (`lean-cli` or `builtin-fallback`). The store keeps an append-only JSONL
audit journal of additions, edges and status transitions.

## Threat model and mitigations

| Threat | Mitigation |
|---|---|
| Fabricated proof | only kernel acceptance counts; banned tokens |
| Hidden `sorry` | token scan plus axiom policy (`sorryAx` never allowed) |
| Forged axiom report printed by the script | exact full-name match and exactly one report |
| New axiom introduced | `#print axioms` policy check |
| Statement weakened silently | statements generated from structured candidates |
| Timeout hides divergence | timeout reported as rejection |
| Corrupted store | atomic writes, integrity check, import validation |
| False history | revision-chain validation, duplicate detection |
| Circular dependencies | cycle detection over dependency edges |

## Residual risks

* Lean itself is trusted; a kernel bug is out of scope.
* The FNV label is not a signature; artifact signing is future work.
* Rust/Lean evaluator agreement is tested (differential compilation), not
  proved. The proof `evalB_correct` covers the Lean semantics.
* Lean runs as a subprocess with user permissions; it is not a sandbox. Do not
  verify hostile Lean sources. The token scan blocks `unsafe`/`extern`, but
  defence in depth is recommended.
