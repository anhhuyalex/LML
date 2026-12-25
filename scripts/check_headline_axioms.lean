/-
Check that the headline theorems of the library use only the standard axioms.

    lake env lean --run scripts/check_headline_axioms.lean ROOT_MODULE NAMES_FILE

run from the repository root after `lake build`, where `ROOT_MODULE` is `LeanMachineLearning` and
`NAMES_FILE` is `scripts/headline_theorems.txt` (one name per line, `#` starts a comment). The exit
status is 1 if a listed name is missing, is not a theorem, is listed twice, or depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound`; for a forbidden axiom the script prints
every listed theorem that uses it, with a chain of declarations that leads to it. `sorry`,
`native_decide` and declared axioms are all caught in this way.

Since Lean 4.38 `Lean.collectAxioms` walks the whole dependency closure at every call. Here the
closure of all listed theorems is walked once, with one set of visited declarations, so the cost
hardly grows with the length of the list. The private data of the modules is loaded, because with
the module system the proofs of imported theorems are stored there. A theorem whose proof is not
loaded appears as an axiom, so it is reported and not passed over.

Private data is loaded only for the modules that declare a listed name and for what they import.
For the whole library the number of mapped files exceeds the usual limit of a Linux process
(`vm.max_map_count = 65530`).
-/
import Lean

open Lean

/-- The axioms that a headline theorem may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations that `info` mentions in its type and its value and, for an inductive type, its
constructors. -/
def directDependencies (info : ConstantInfo) : Array Name :=
  let deps := info.type.getUsedConstants
  let deps := match info.value? (allowOpaque := true) with
    | some value => deps ++ value.getUsedConstants
    | none => deps
  match info with
  | .inductInfo v => deps ++ v.ctors.toArray
  | _ => deps

/-- All declarations that the names `roots` depend on, in the order in which they are found. -/
def dependencyClosure (find? : Name → Option ConstantInfo) (roots : Array Name) : Array Name :=
  Id.run do
    let mut visited : Std.HashSet Name := {}
    let mut order := #[]
    let mut stack := roots
    while !stack.isEmpty do
      let name := stack.back!
      stack := stack.pop
      if visited.contains name then continue
      visited := visited.insert name
      order := order.push name
      if let some info := find? name then
        stack := (directDependencies info).foldl (init := stack) fun stack dep =>
          if visited.contains dep then stack else stack.push dep
    return order

/-- For every declaration of `closure` that depends on `target`: the next declaration on a shortest
chain from it to `target`. -/
def nextTowards (find? : Name → Option ConstantInfo) (closure : Array Name) (target : Name) :
    Std.HashMap Name Name := Id.run do
  let mut users : Std.HashMap Name (Array Name) := {}
  for name in closure do
    if let some info := find? name then
      for dep in directDependencies info do
        users := users.alter dep fun users? => some ((users?.getD #[]).push name)
  let mut next : Std.HashMap Name Name := {}
  let mut queue := #[target]
  let mut i := 0
  while h : i < queue.size do
    let name := queue[i]
    i := i + 1
    for user in users.getD name #[] do
      if user != target && !next.contains user then
        next := next.insert user name
        queue := queue.push user
  return next

/-- The chain of declarations from `name` to `target`. -/
partial def chainTo (next : Std.HashMap Name Name) (name target : Name) : List Name :=
  if name == target then [name] else
    match next[name]? with
    | some successor => name :: chainTo next successor target
    | none => [name]

/-- The problems with the theorems `names`, as messages, and the number of declarations visited. -/
def headlineProblems (find? : Name → Option ConstantInfo) (names : Array Name) :
    Array String × Nat := Id.run do
  let mut problems := #[]
  let mut seen : Std.HashSet Name := {}
  for name in names do
    if seen.contains name then problems := problems.push s!"{name}: listed twice"
    seen := seen.insert name
    match find? name with
    | none => problems := problems.push s!"{name}: no such declaration"
    | some (.thmInfo _) => pure ()
    | some _ => problems := problems.push s!"{name}: not a theorem"
  let closure := dependencyClosure find? names
  for name in closure do
    let problem? := match find? name with
      | none => if seen.contains name then none else some "a declaration that is not loaded"
      | some (.axiomInfo _) => if allowedAxioms.contains name then none else some "the axiom"
      | some _ => none
    if let some problem := problem? then
      let next := nextTowards find? closure name
      for headline in names do
        if headline == name || next.contains headline then
          let chain := " -> ".intercalate ((chainTo next headline name).map toString)
          problems := problems.push s!"{headline}: uses {problem} {name}\n    {chain}"
  return (problems, closure.size)

/-- The check applied to an invented theorem that uses `sorryAx` through an invented lemma. If it
finds no problem, the check itself is broken. -/
def selfTestPasses (find? : Name → Option ConstantInfo) : Bool :=
  let theoremInfo (name : Name) (value : Expr) : ConstantInfo :=
    .thmInfo { name, levelParams := [], type := mkConst ``False, value }
  let find? (name : Name) : Option ConstantInfo :=
    if name == `selfTestLemma then
      some (theoremInfo name (mkApp2 (mkConst ``sorryAx [0]) (mkConst ``False) (mkConst ``false)))
    else if name == `selfTestTheorem then some (theoremInfo name (mkConst `selfTestLemma))
    else find? name
  (headlineProblems find? #[``And.comm]).1.isEmpty &&
    (headlineProblems find? #[``And.comm, `selfTestTheorem]).1.size == 1

/-- The names in the file `path`: one per line, without comments and empty lines. -/
def readNames (path : System.FilePath) : IO (Array Name) := do
  let lines ← IO.FS.lines path
  return lines.filterMap fun line =>
    let name := (line.takeWhile (· != '#')).trimAscii.toString
    if name.isEmpty then none else some name.toName

/-- The modules that declare one of `names`, found among the public declarations of `rootModule`.
The result is copied, because the memory of the environment is released. -/
unsafe def declaringModules (rootModule : Name) (names : Array Name) : IO (Array Name) := do
  let env ← importModules #[{ module := rootModule }] {} (level := .exported)
  let mut modules : Array String := #[]
  for name in names do
    if let some idx := env.getModuleIdxFor? name then
      if let some module := env.header.moduleNames[idx.toNat]? then
        let module := String.ofList module.toString.toList
        unless modules.contains module do modules := modules.push module
  env.freeRegions
  return modules.map String.toName

unsafe def main (args : List String) : IO UInt32 := do
  let [rootModule, namesFile] := args
    | IO.eprintln "usage: check_headline_axioms.lean ROOT_MODULE NAMES_FILE"; return 2
  let names ← readNames namesFile
  if names.isEmpty then
    IO.eprintln s!"::error::{namesFile} lists no theorem"; return 2
  initSearchPath (← findSysroot)
  let start ← IO.monoMsNow
  let modules ← declaringModules rootModule.toName names
  let env ← importModules (modules.map fun module => { module }) {} (level := .private)
  let imported ← IO.monoMsNow
  let find? := env.find? (skipRealize := true)
  unless selfTestPasses find? do
    IO.eprintln "::error::the axiom check does not detect `sorry`"; return 2
  let (problems, visited) := headlineProblems find? names
  for problem in problems do IO.println problem
  let finish ← IO.monoMsNow
  IO.println s!"{names.size} headline theorems, {visited} declarations visited \
    (import {imported - start} ms, check {finish - imported} ms)"
  if problems.isEmpty then
    IO.println "All of them use only propext, Classical.choice and Quot.sound."
    return 0
  IO.println s!"::error::{problems.size} problem(s) with the headline theorems"
  return 1
