# Epistemic model

Every knowledge object has exactly one status. Statuses are not a confidence
score and are never collapsed into one another.

| Status | Meaning | May it be cited as a theorem? |
|---|---|---|
| `proposed` | candidate, possibly unformalised | no |
| `formalized` | a Lean proposition that elaborates | no |
| `under_investigation` | search opened | no |
| `experimentally_supported` | bounded/exact computational support only | **no** |
| `proof_attempted` | a kernel-accepted script exists, artifact pending | no |
| `formally_verified` | kernel accepted a proof under policy | **yes** |
| `refuted` | kernel accepted a counterexample certificate | it is a theorem that the claim is false |
| `inconclusive` | search exhausted without a verdict | no |
| `open` | problem recorded, research not started | no |
| `axiom_dependent` | verified relative to declared non-policy axioms | only with the axioms exposed |

## Transition relation

The authoritative table is `Athanor.Core.canTransition`. Kernel-proved facts:

* `experimental_support_is_not_proof`:
  `canTransition experimentallySupported formallyVerified = false`
* `proposal_cannot_be_verified`:
  `canTransition proposed formallyVerified = false`
* `verification_requires_attempt`: any status that may move to
  `formally_verified` is `proof_attempted`, `formally_verified` (re-statement)
  or `axiom_dependent` (re-verification).
* `refuted_terminal`: `canTransition refuted t = true ↔ t = refuted`.
* `refutation_needs_investigation`:
  `canTransition proposed refuted = false`.
* `failed_search_is_not_refutation`: `proof_attempted → refuted` is legal only
  as an explicit refutation step; a failed attempt remains `inconclusive`.

The Rust mirror is compared against the Lean table for all 100 pairs by
`transition_table_matches_the_lean_core_pair_by_pair`.

## Store-level obligations

Beyond the status table, the persistence layer refuses:

* `formally_verified` without a Lean statement,
* `formally_verified` without a proof artifact,
* revision chains that start anywhere but `proposed` (or creation),
* non-contiguous revision chains,
* illegal transitions recorded in history,
* edges to missing nodes,
* dependency lists that disagree with `depends_on` edges,
* dependency cycles,
* duplicate ids and duplicate statements of the same kind.

## What each outcome licenses

* **Verified**: may be used as a theorem, with the exact artifact and axiom
  list attached.
* **Refuted**: the *universal* claim is false; the witness instance is proved.
* **Inconclusive**: nothing may be concluded. Reports must say so.
* **Experimentally supported**: a hypothesis worth proving; never a proof.
* **Axiom dependent**: a theorem whose truth is relative to exposed axioms.

## Language rules for reports

HERMES emits fixed disclaimers: bounded exhaustion is not universal proof;
novelty is not claimed; generated prose is not a publication; only
`formally_verified` statements are theorems.
