import Lake
open Lake DSL

package athanor where
  version := v!"0.1.0"
  description := "ATHANOR — Autonomous Scientific Discovery Engine (trusted Lean core)"
  license := "MIT"

lean_lib Athanor where
  roots := #[`Athanor]

@[default_target]
lean_exe «athanor-cli» where
  root := `Athanor.CLI
