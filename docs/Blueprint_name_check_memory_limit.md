# Why the blueprint name check fails on our machines

Report of 26 December 2026. It concerns `lake exe checkdecls blueprint/lean_decls`.

## Summary

- The check crashes on our machines. It does not report a missing theorem, and it is not caused by an error in the Lean code.
- The cause is a Linux setting that limits how many memory mappings one process may have. The library has grown past it. The machine has plenty of free memory.
- A lighter version of the check gives the full answer. All 14,516 Lean names in the blueprint exist (commit `ce7414fc0`).
- The push that was approved has not been made. It was waiting for this check.

## What the check is for

The blueprint names the Lean theorem behind each statement with `\lean{...}`. The file `blueprint/lean_decls` lists all these names. The program `checkdecls` loads the library and asks Lean whether each name exists. It catches a theorem that was renamed or deleted in Lean but not in the blueprint.

## Why it crashes

Lean does not read a compiled file into memory. It asks Linux to *map* the file, which means that the file appears in memory and its parts are read when they are needed. Linux limits the number of mappings of one process (`vm.max_map_count`). On our login machine the limit is 65,530, the usual default.

`checkdecls` loads every module that the library uses, directly or indirectly, including Mathlib and Tau Ceti. That is about 15,500 modules. Most of them have three compiled files, so there are about 45,600 files, and one module needs about four mappings.

I ran the check and counted its mappings until it crashed:

| Quantity | Measured |
|---|---|
| Largest number of mappings seen | 65,114 (the limit is 65,530) |
| Memory in use by the check | 3.7 GB |
| Free memory on the machine at that time | about 740 GB |
| Size of the file at which it failed | 0.56 MB |

The error message says "failed to allocate ... Cannot allocate memory". This is misleading: Linux gives the same message when the number of mappings is used up.

The file named in the message (`SphereMeanVolume`) is not at fault. It is only the file that was next when the limit was reached. The same crash happens on the cluster nodes.

## What I was doing when you stopped me

You had approved the push if the full checks passed. Every other check gave the expected result: the build, the linter, the axiom check, the blueprint references and the 97 book tests. The name check was the only one without an answer.

I then tried a substitute: a Lean file that asks only about the 279 names added to the list since the last push. It loads the 133 changed modules and not the whole library.

1. The first try, on a cluster node, failed. The node uses a packed copy of our Lean packages, and that copy lacks a Tau Ceti module that the new Ising files need.
2. The second try, on the login machine, was running when you stopped it. It gave no result.

This substitute was also weaker than the real check, because it did not cover the older names. The method below replaces it.

## The check that works

Most of the mappings are for proofs and other private data. To know that a theorem exists, Lean needs only the public part of each module. So I loaded only the public parts.

| | `checkdecls` | Public parts only |
|---|---|---|
| Result | crashes | all 14,516 names found, none missing |
| Mappings | 65,114 at the crash | 40,191 |
| Time | 28 s until the crash | 24 s |

One detail needs care. Loading `LeanMachineLearning` this way does not load modules that are imported privately. The first run therefore reported 36 names as missing, although they exist. After I added the outside modules that our files import, 11 were left. These are Tau Ceti theorems from 7 modules that we use only indirectly. After I added those modules too, no name was missing. The original check does load these 7 modules, so it would find the 11 names.

## What this means for GitHub

The build on GitHub also runs `checkdecls`. I do not know if it will hit the limit, because its machines have their own setting, which I have not checked. The latest builds of `main` were cancelled by newer pushes, so they do not tell us. The build of `ca00d817e` was still running when I wrote this. If it fails at the blueprint step with "failed to allocate", the cause is the one described here.

## Options

1. **Use the light check on our machines (recommended).** It needs no special rights and takes about half a minute. The work left is to make a script that finds the extra modules by itself. The code is below.
2. **Raise the limit.** An administrator can run `sysctl -w vm.max_map_count=262144`. This also repairs the other tools that load the whole library, such as the linter, which we now run in four parts. We need the administrators for this, on every node.
3. **Change nothing.** We would then depend on GitHub for this check, and learn of a missing name only after a push.

The library keeps growing, so without option 1 or 2 more tools will reach the limit.

## Appendix: the light check

Run it from the root of a built checkout with `lake env lean --run Check.lean blueprint/lean_decls modules.txt`. The file `modules.txt` lists the extra modules, one on each line.

```lean
import Lean
open Lean
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let extra : Array Import := (← IO.FS.lines args[1]!).map fun l => { module := l.toName }
  -- `.exported` loads only the public part of each module
  let env ← importModules (#[{ module := `LeanMachineLearning }] ++ extra) {}
    (level := OLeanLevel.exported)
  let mut missing := 0
  for line in ← IO.FS.lines args[0]! do
    unless line.isEmpty || env.contains line.toName do
      missing := missing + 1
      IO.println s!"{line} is missing."
  return if missing == 0 then 0 else 1
```
