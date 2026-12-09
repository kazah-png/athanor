/-
  ATHANOR — Trust policy of the verification pipeline.

  The kernel is the only authority. This module records the *policy*: which
  axioms the project accepts in a verified proof, and which tokens are banned
  from generated sources. The Rust verifier enforces the same policy
  mechanically and reads this module's output as the single source of truth.
-/
namespace Athanor.Verification

/-- Axioms accepted in verified proofs. `propext`, `Quot.sound` and
    `Classical.choice` are the standard Lean trust base; nothing else is
    accepted. In particular, no project-specific axiom is trusted. -/
def trustedAxioms : List Lean.Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Tokens that must not occur in generated proof sources. `sorry` and
    `admit` would fabricate proofs; `axiom`, `unsafe`, `implemented_by`,
    `extern` and `native_decide` would extend the trusted base. -/
def forbiddenTokens : List String :=
  ["sorry", "admit", "axiom", "unsafe", "implemented_by", "extern",
   "native_decide", "opaque"]

/-- The `sorry` axiom is not part of the trusted base. -/
theorem sorry_not_trusted : (``sorryAx : Lean.Name) ∉ trustedAxioms := by
  decide

/-- The standard axioms are accepted. -/
theorem propext_trusted : (``propext : Lean.Name) ∈ trustedAxioms := by
  decide

theorem choice_trusted : (``Classical.choice : Lean.Name) ∈ trustedAxioms := by
  decide

theorem quot_trusted : (``Quot.sound : Lean.Name) ∈ trustedAxioms := by
  decide

/-- Build provenance recorded with every verification artifact. -/
structure Provenance where
  leanVersion : String
  githash : String
  kernel : String := "lean4"
  verifying : Bool := true
  deriving Repr

def Provenance.current : Provenance :=
  { leanVersion := Lean.versionString, githash := Lean.githash }

end Athanor.Verification
