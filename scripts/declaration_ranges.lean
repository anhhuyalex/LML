/-
Print the module and source lines of Lean declarations, one tab-separated line each:

    name  module  first line  last line

Usage, from the repository root after `lake build`:

    lake env lean --run scripts/declaration_ranges.lean ROOT_MODULE NAMES_FILE

`ROOT_MODULE` (for example `LeanMachineLearning`) is imported, so every declaration it depends on,
Mathlib's included, can be looked up. `NAMES_FILE` has one declaration name per line, as in
`blueprint/lean_decls`. A name that is not found is reported on standard error and the script exits
with status 1. `scripts/link_blueprint_to_source.py` turns the output into GitHub links.
-/
import Lean

open Lean

/-- The line of `name` for the output, or `none` if the environment does not know it. -/
def declarationRangeLine (env : Environment) (name : Name) : IO (Option String) := do
  let some moduleIdx := env.getModuleIdxFor? name | return none
  let some module := env.header.moduleNames[moduleIdx.toNat]? | return none
  let ranges? ← (findDeclarationRanges? name : CoreM _).toIO'
    { fileName := "", fileMap := default } { env }
  let some ranges := ranges? | return none
  return some s!"{name}\t{module}\t{ranges.range.pos.line}\t{ranges.range.endPos.line}"

unsafe def main (args : List String) : IO UInt32 := do
  let [rootModule, namesFile] := args
    | IO.eprintln "usage: declaration_ranges.lean ROOT_MODULE NAMES_FILE"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := rootModule.toName }] {}
  let mut missing := 0
  for line in ← IO.FS.lines namesFile do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    match ← declarationRangeLine env line.toName with
    | some out => IO.println out
    | none =>
      IO.eprintln s!"{line}: no source position found"
      missing := missing + 1
  return if missing == 0 then 0 else 1
