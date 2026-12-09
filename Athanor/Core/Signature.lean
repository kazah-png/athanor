/-
  ATHANOR — Typed statements and node kinds.

  A `Statement` bundles the mathematical identity of a knowledge object with
  its current epistemic status. `advance` is a *checked* status transition:
  it refuses illegal moves, and it refuses verification of objects that have
  no formal Lean statement attached. The accompanying theorems show that the
  refusal conditions are real, not decorative.
-/
import Athanor.Core.Epistemic

namespace Athanor.Core

inductive Domain where
  | numberTheory
  | combinatorics
  | graphTheory
  | algebra
  | discreteMath
  | analysis
  | logic
  deriving Repr, DecidableEq, Inhabited

def Domain.tag : Domain → String
  | .numberTheory => "number_theory"
  | .combinatorics => "combinatorics"
  | .graphTheory => "graph_theory"
  | .algebra => "algebra"
  | .discreteMath => "discrete_math"
  | .analysis => "analysis"
  | .logic => "logic"

def Domain.ofTag? : String → Option Domain
  | "number_theory" => some .numberTheory
  | "combinatorics" => some .combinatorics
  | "graph_theory" => some .graphTheory
  | "algebra" => some .algebra
  | "discrete_math" => some .discreteMath
  | "analysis" => some .analysis
  | "logic" => some .logic
  | _ => none

inductive NodeKind where
  | definition
  | theorem
  | lemma
  | conjecture
  | proof
  | counterexample
  | structure_
  | axiom
  | researchProblem
  | experiment
  deriving Repr, DecidableEq, Inhabited

def NodeKind.tag : NodeKind → String
  | .definition => "definition"
  | .theorem => "theorem"
  | .lemma => "lemma"
  | .conjecture => "conjecture"
  | .proof => "proof"
  | .counterexample => "counterexample"
  | .structure_ => "structure"
  | .axiom => "axiom"
  | .researchProblem => "research_problem"
  | .experiment => "experiment"

def NodeKind.ofTag? : String → Option NodeKind
  | "definition" => some .definition
  | "theorem" => some .theorem
  | "lemma" => some .lemma
  | "conjecture" => some .conjecture
  | "proof" => some .proof
  | "counterexample" => some .counterexample
  | "structure" => some .structure_
  | "axiom" => some .axiom
  | "research_problem" => some .researchProblem
  | "experiment" => some .experiment
  | _ => none

structure Statement where
  id : String
  kind : NodeKind
  domain : Domain
  status : EpistemicStatus
  /-- The formal Lean type this object denotes, when formalised. -/
  leanType : Option String := none
  /-- Free-form provenance of the object. -/
  source : String := ""
  deriving Repr

/-- A checked status transition. Verification requires that a formal
    statement exists; everything else is governed by `canTransition`. -/
def Statement.advance (s : Statement) (t : EpistemicStatus) : Except String Statement :=
  if !canTransition s.status t then
    .error s!"illegal epistemic transition: {s.status.tag} -> {t.tag}"
  else if t = .formallyVerified && s.leanType.isNone then
    .error "cannot mark an object formally verified without a formal statement"
  else
    .ok { s with status := t }

theorem advance_rejects_illegal_transition (s : Statement) (t : EpistemicStatus)
    (h : canTransition s.status t = false) :
    ∃ e, s.advance t = .error e := by
  unfold Statement.advance
  simp only [h, Bool.not_false, ite_true]
  exact ⟨_, rfl⟩

theorem advance_verified_requires_formal_statement (s : Statement)
    (h : s.leanType = none)
    (hallowed : canTransition s.status .formallyVerified = true) :
    s.advance .formallyVerified =
      .error "cannot mark an object formally verified without a formal statement" := by
  unfold Statement.advance
  simp [hallowed, h]

end Athanor.Core
