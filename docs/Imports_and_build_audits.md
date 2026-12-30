# Imports and build audits

This page is for people who add Lean files to this library or look after its build. The first part gives the rules for imports. The second part lists checks that show whether the build is still as fast as it can be. The measurements are from 27 to 29 December 2026.

## Why most imports are private

A file that writes `public import X` passes `X` on to every file that imports it. A plain `import X` keeps `X` to itself. When a statement or a public definition in `X` changes, Lake rebuilds the files that import `X`, and then continues upward only through public imports.

Commit `e53b891fb` made 5,099 public imports private and added the direct imports that were then missing. The effect, computed from the import graph:

| Library files rebuilt after a change to a public declaration | Before | After |
|---|---|---|
| Average over all files | 69 | 7.4 |
| Worst case | 1,070 | 339 |

## Rules for new files and for merges

1. **Write plain `import` by default.** Use `public import X` only if a name from `X` occurs in a statement or in a public definition of the file.
2. **Import what the file uses.** Do not rely on another file to pass a module on. If a name is not found, import the file that declares it. A failing tactic such as `positivity`, or an instance that is not found, often has the same cause: the file that declares the extension or the instance is not imported.
3. **Remove an `open` that has no effect.** If Lean reports an unknown namespace on an `open` line, the file usually does not use that namespace, and the name can be dropped.

If Lean says that a name "exists but is imported privately; consider adding `public import X`", the message names the right module. Check rule 1 to decide whether the import has to be public.

When you merge `main` into a branch, keep the imports of both sides. If a module is then imported twice, keep the public import only if rule 1 asks for it. Then run a full build.

## Audits

Run these about once a month, after an update of Tau Ceti or Mathlib, or when CI feels slow. The scripts for checks 2 to 4 are not in this repository. They are on the lab disk, in `/mnt/cup/labs/norman/qanguyen/lml-worktrees/shake-notes`, and the `README.md` there explains them.

### 1. Find the slowest CI step

Compare the step times of the last few successful runs on `main`, and work on the slowest step first. These are the times of four runs on 28 and 29 December:

| Step | Minutes |
|---|---|
| Build and lint project | 3 to 43 |
| Build the blueprint | 10 to 12 |
| Build and validate leanviz | 8 to 12 |
| Build the Talagrand book | 6 to 12 |
| Build the referee site | 5 to 6 |
| Build the Zdeborova book | 1.5 to 3 |

The time of "Build and lint project" depends mostly on how many files changed. The 43 minutes are from the commit that changed the imports of 2,185 files. If a small change takes that long, look in the log to see whether the previous build was restored.

### 2. Count the files that a small change rebuilds

In a spare worktree that is fully built, add a theorem to `LeanMachineLearning/ForMathlib/Analysis/SpecialFunctions/Tanh.lean`, run `lake build`, and count the lines that contain `Built LeanMachineLearning`. On 27 December there were 115, down from 1,625 before the first import change. A much larger number means that public imports have come back into files that many others use.

### 3. Find the imports that can be made private

Run `lake shake` in six parts, because one process cannot load the whole library. Then run `privatize.py CHECKOUT all`. Without `--write` it changes nothing and only prints what it would do. Do not run `lake shake --fix`: it adds imports that are not needed to more than 1,000 files.

### 4. Check a large import change

Run the full build, the lint and the axiom check. Then compare the compiled statements before and after with `dump.sh`. A build does not show every change: in the first import change, six theorems switched to a different but equal instance without any error.

### 5. Look for slow proofs

One slow file can hold up every file that waits for it. The tool `agent/tools/slow_proofs`, in the `autoform` repository that contains this checkout, ranks the slowest proofs.

### 6. Check the CI caches

GitHub keeps 10 GB of caches for the repository and deletes the least recently used ones beyond that. One saved Lean build takes about 5.2 GB, so the space is always nearly full. Check in the log of a recent run that the Lean build and the finished book pages were restored.

### Not worth auditing

Merging small files would save less than a minute per full build.
