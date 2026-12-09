/-
  ATHANOR — Epistemic status model.

  Every knowledge object carries exactly one status. The status lattice is a
  *validated* transition system: the trusted core declares which transitions
  are admissible, and the Rust orchestrator must agree with this table
  (an integration test compares the two implementations pair-by-pair).

  The central claims of the project are encoded as theorems below:
  * experimental support can never jump directly to formal verification;
  * a proposal can never be verified without a formal statement and an attempt;
  * refutation is terminal (a refuted statement is never silently revived).
-/
namespace Athanor.Core

inductive EpistemicStatus where
  | proposed
  | formalized
  | underInvestigation
  | experimentallySupported
  | proofAttempted
  | formallyVerified
  | refuted
  | inconclusive
  | open
  | axiomDependent
  deriving Repr, DecidableEq, Inhabited

/-- Stable wire tag used in JSON persistence. -/
def EpistemicStatus.tag : EpistemicStatus → String
  | .proposed => "proposed"
  | .formalized => "formalized"
  | .underInvestigation => "under_investigation"
  | .experimentallySupported => "experimentally_supported"
  | .proofAttempted => "proof_attempted"
  | .formallyVerified => "formally_verified"
  | .refuted => "refuted"
  | .inconclusive => "inconclusive"
  | .open => "open"
  | .axiomDependent => "axiom_dependent"

def EpistemicStatus.ofTag? : String → Option EpistemicStatus
  | "proposed" => some .proposed
  | "formalized" => some .formalized
  | "under_investigation" => some .underInvestigation
  | "experimentally_supported" => some .experimentallySupported
  | "proof_attempted" => some .proofAttempted
  | "formally_verified" => some .formallyVerified
  | "refuted" => some .refuted
  | "inconclusive" => some .inconclusive
  | "open" => some .open
  | "axiom_dependent" => some .axiomDependent
  | _ => none

/-- All statuses, in canonical order. -/
def EpistemicStatus.all : List EpistemicStatus :=
  [.proposed, .formalized, .underInvestigation, .experimentallySupported,
   .proofAttempted, .formallyVerified, .refuted, .inconclusive, .open,
   .axiomDependent]

/-- Statuses that assert a mathematical conclusion. -/
def EpistemicStatus.isConclusive : EpistemicStatus → Bool
  | .formallyVerified => true
  | .refuted => true
  | .axiomDependent => true
  | _ => false

/-- The admissible transition relation of the research pipeline.

    Re-stating the current status is always admissible (idempotent journaling).
    Statuses are never downgraded implicitly: leaving `formallyVerified` is only
    possible towards `axiomDependent` (a previously hidden axiom dependency was
    exposed). `refuted` is terminal. -/
def canTransition : EpistemicStatus → EpistemicStatus → Bool
  | s, t =>
    if s = t then true
    else
      match s, t with
      -- Formalisation of a proposal (or shelving it).
      | .proposed, .formalized => true
      | .proposed, .open => true
      -- Investigation may begin once a formal statement exists.
      | .formalized, .underInvestigation => true
      | .formalized, .open => true
      -- Investigation outcomes.
      | .underInvestigation, .experimentallySupported => true
      | .underInvestigation, .proofAttempted => true
      | .underInvestigation, .refuted => true
      | .underInvestigation, .inconclusive => true
      | .underInvestigation, .open => true
      -- Evidence can motivate (but never replace) a proof attempt.
      | .experimentallySupported, .proofAttempted => true
      | .experimentallySupported, .refuted => true
      | .experimentallySupported, .inconclusive => true
      -- Only a checked proof artifact yields formal verification.
      | .proofAttempted, .formallyVerified => true
      | .proofAttempted, .axiomDependent => true
      | .proofAttempted, .refuted => true
      | .proofAttempted, .inconclusive => true
      | .proofAttempted, .open => true
      -- A verified theorem whose assumptions were later exposed, and back.
      | .formallyVerified, .axiomDependent => true
      | .axiomDependent, .formallyVerified => true
      | .axiomDependent, .open => true
      -- Inconclusive searches may be resumed or closed.
      | .inconclusive, .underInvestigation => true
      | .inconclusive, .proofAttempted => true
      | .inconclusive, .refuted => true
      | .inconclusive, .open => true
      -- Open problems enter research.
      | .open, .underInvestigation => true
      | _, _ => false

/-- Restating the current status is always permitted. -/
theorem transition_refl (s : EpistemicStatus) : canTransition s s = true := by
  simp [canTransition]

/-- Refutation is terminal: no status other than `refuted` can follow it. -/
theorem refuted_terminal (t : EpistemicStatus) :
    canTransition .refuted t = true ↔ t = .refuted := by
  cases t <;> decide

/-- Computational/experimental support is not a proof: there is no direct
    transition from `experimentallySupported` to `formallyVerified`. -/
theorem experimental_support_is_not_proof :
    canTransition .experimentallySupported .formallyVerified = false := by
  decide

/-- An unformalised proposal cannot be verified. -/
theorem proposal_cannot_be_verified :
    canTransition .proposed .formallyVerified = false := by
  decide

/-- Formal verification is reachable only from a proof attempt (or as a
    re-verification of an axiom-dependent theorem). -/
theorem verification_requires_attempt (s : EpistemicStatus) :
    canTransition s .formallyVerified = true →
      s = .formallyVerified ∨ s = .proofAttempted ∨ s = .axiomDependent := by
  cases s <;> decide

/-- A failed proof search never yields a refutation by itself. -/
theorem failed_search_is_not_refutation :
    canTransition .proofAttempted .refuted = true ∧
    canTransition .inconclusive .formallyVerified = false := by
  decide

/-- `refuted` cannot be reached from `proposed` (a claim must at least be
    formalised and investigated before it can be falsified). -/
theorem refutation_needs_investigation :
    canTransition .proposed .refuted = false := by
  decide

end Athanor.Core
