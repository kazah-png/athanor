/-
  ATHANOR — trusted-core command line surface.

  Emits the epistemic transition table and the trust policy as JSON. The Rust
  orchestrator consumes these outputs; an integration test requires its own
  implementation of the transition relation to be *identical* pair-by-pair,
  which keeps the runtime and the formal model from drifting apart.
-/
import Athanor

namespace Athanor.CLI

open Athanor Athanor.Core Athanor.Verification

/-- Wire encoding for the simple ASCII identifiers used by the core. -/
def jsonString (s : String) : String := "\"" ++ s ++ "\""

def statusPairs : List (EpistemicStatus × EpistemicStatus) :=
  EpistemicStatus.all.flatMap (fun a => EpistemicStatus.all.map (fun b => (a, b)))

def transitionJson : String :=
  let items := statusPairs.map (fun (a, b) =>
    "{\"from\":" ++ jsonString a.tag ++ ",\"to\":" ++ jsonString b.tag ++
    ",\"allowed\":" ++ (if canTransition a b then "true" else "false") ++ "}")
  "{\"statuses\":[" ++ String.intercalate "," (EpistemicStatus.all.map (fun s => jsonString s.tag)) ++
  "],\"transitions\":[" ++ String.intercalate "," items ++ "]}"

def axiomPolicyJson : String :=
  "{\"trusted_axioms\":[" ++
  String.intercalate "," (trustedAxioms.map (fun n => jsonString n.toString)) ++
  "],\"forbidden_tokens\":[" ++
  String.intercalate "," (forbiddenTokens.map jsonString) ++
  "],\"lean_version\":" ++ jsonString Lean.versionString ++
  ",\"githash\":" ++ jsonString Lean.githash ++ "}"

def infoJson : String :=
  "{\"engine\":\"athanor\",\"component\":\"trusted-core\"," ++
  "\"lean_version\":" ++ jsonString Lean.versionString ++
  ",\"githash\":" ++ jsonString Lean.githash ++
  ",\"statuses\":" ++ Nat.repr EpistemicStatus.all.length ++ "}"

end Athanor.CLI

/-- Executable entry point (must live at the root namespace). -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["epistemic-table"] => IO.println Athanor.CLI.transitionJson; return 0
  | ["axiom-policy"] => IO.println Athanor.CLI.axiomPolicyJson; return 0
  | ["info"] => IO.println Athanor.CLI.infoJson; return 0
  | _ =>
    IO.eprintln "usage: athanor-cli (epistemic-table | axiom-policy | info)"
    return 2
