# GitHub Workflow Guide — anhhuyalex/LML

This document explains how the CI/CD pipeline works for the LML fork and what to keep in mind when modifying Lean source, documentation, or the website at https://anhhuyalex.github.io/LML/.

---

## Overview

The workflow lives at `.github/workflows/build.yml` and runs on every push to `main`, every PR targeting `main`, and manual dispatch. It builds the Lean library, runs linters, generates documentation and the leanviz visualization, and deploys the assembled website to GitHub Pages on pushes only.

Monitor runs at: https://github.com/anhhuyalex/LML/actions

The live site is at: https://anhhuyalex.github.io/LML/

---

## What the workflow builds

| Output | URL path | Source | Built on |
|---|---|---|---|
| Landing page | `/` | `home_page/index.html` | push + PR |
| Tutorial docs (Verso) | `/tutorial/` | `LMLTutorial/` via `scripts/build_docs.sh` | push + PR |
| Exposition (interactive theorem browser) | `/exposition/` | `LeanMachineLearning/exposition` tool + Lean source | push only |
| Repository statistics | `/exposition/stats/` | Referee's collected data via `scripts/build_stats.py` | full site on push; example tests on PR + manual |
| Blueprint (web and PDF) | `/blueprint/`, `/blueprint.pdf` | `leanprover-community/docgen-action` (`api-docs: false`) | push + PR |
| Leanviz declaration browser | `/leanviz/?p=lml#/` | compiled project via `scripts/build_leanviz.sh` | push + PR + manual |

The exposition step is skipped on PRs to save build time — you only get it after merging to `main`.

---

## Build pipeline, step by step

Before the main build, a separate **Check Stats from a clean checkout** job runs the statistics calculations, small-example website assembly, and desktop/phone browser checks. The main build waits for it to pass. This catches missing Python modules and frontend assets before spending time compiling Lean.

1. **Free disk space** — deletes Android SDK (~12 GB) to make room for Mathlib's `.olean` cache.
2. **Build and lint** (`leanprover/lean-action`) — compiles the library, runs all linters, and checks that `LeanMachineLearning.lean` is up to date via `mk_all`. Three steps prepare it:
   - *Restore the previous build*: the `.lake` folder of the last build with the same `lean-toolchain` and `lake-manifest.json` comes from the GitHub Actions cache. `lean-action` would do this itself; the workflow does it (and saves the build afterwards) so that the next step can run in between.
   - *Install elan*.
   - *Fetch the index of Tau Ceti's compiled files*: Tau Ceti publishes the compiled files of each toolchain tag and each daily tag `main-YYYY-MM-DD` in its trusted Lake cache. With that index, and `LAKE_ARTIFACT_CACHE=true` during the build, Lake downloads every Tau Ceti module that the restored build lacks instead of compiling it: modules that LML starts to import, or all of them after a Tau Ceti bump. Lake also copies the Mathlib and LML outputs into this cache, several GB, so it lives on the runner's scratch disk `/mnt/lake-cache`. If the cache is unavailable, the modules are compiled as before.
3. **Build exposition** — on pushes, the pinned Referee action collects declarations, maintains its provenance ledger, compares the previous build, and renders the site.
4. **Build Verso docs** (`scripts/build_docs.sh`) — builds the tutorial using `lake exe tutorial`.
5. **Build the blueprint** — `docgen-action` builds the blueprint's PDF and web pages and runs `checkdecls`. It no longer builds the API documentation (doc-gen4): the site has no `/docs/` pages.
6. **Link the blueprint to the source code** — leanblueprint links each `\lean{...}` name to `<dochome>/find/#doc/<name>`, an API documentation page. `scripts/declaration_ranges.lean` looks up the module and lines of every name in `blueprint/lean_decls`, and `scripts/link_blueprint_to_source.py` rewrites those links into GitHub permalinks: LML at the commit of the build, Mathlib, Tau Ceti and the other dependencies at the commits of `lake-manifest.json`, and Lean core at the tag of `lean-toolchain`. A name without a source location fails the step.
7. **Assemble exposition and Stats** — copy Referee's site, then use its collected-data output to add the Stats page and navigation. This does not run another Lean extraction.
8. **Build and validate leanviz** — sets up .NET 10, builds pinned reader/generator sources in a temporary directory, generates `home_page/leanviz/`, and checks the bundle and browser rendering. This also runs on PRs and manual dispatch; failures fail the workflow.
9. **Validate Stats** — test a small example on every run, and the full assembled Stats site on pushes. Checks include desktop and phone browser interactions.
10. **Deploy** — on pushes, upload all of `home_page/` as one GitHub Pages artifact and deploy it.

---

## Subtleties and gotchas

### `LeanMachineLearning.lean` must stay in sync

The `mk_all-check: true` flag in the workflow verifies that the root import file `LeanMachineLearning.lean` lists every `.lean` file in the library. If you add or delete a file without regenerating this index, the build fails with:

```
The file 'LeanMachineLearning.lean' is out of date: run `lake exe mk_all` to update it
```

Fix: run `lake exe mk_all` locally after adding or deleting any `.lean` file, then commit the updated `LeanMachineLearning.lean`.

### Linter requirements for new code

The workflow runs all Mathlib linters. Two that commonly trip up new files:

- **`docBlame`** — every field of a `structure` needs a `/-- ... -/` doc string. The parent structure's doc string is not enough; each field must have its own.
- **`unusedArguments`** — theorem hypotheses that appear in the signature but are not referenced in the proof body will cause a lint error. Either use the hypothesis in the proof, or prefix it with `_` (e.g. `(_hρ : 0 < ρ)`) to signal it is intentionally unused.

Lint exemptions can be added to `scripts/nolints.json` as a last resort, but fixing the code is preferred.

### Exposition only deploys on push to `main`

Steps that clone and run the exposition tool are gated on `github.event_name == 'push'`. PRs will build and lint successfully but will not update the exposition output. This is intentional — the full exposition build takes significant time.

### The landing page (`home_page/index.html`)

The upstream repo's `home_page/index.html` is a redirect to `leanmachinelearning.github.io`. This fork replaces it with a simple landing page linking to `/exposition/` and `/tutorial/`. Do not revert this file to the upstream version or the site will bounce visitors to the upstream project.

### Hardcoded fork URLs

If the repository is renamed or transferred, update its public website URL:

- `.github/workflows/build.yml`: the Referee action's `site-url`. Stats source URLs derive from `GITHUB_REPOSITORY`.
- `verso_blueprint/Main.lean` lines 16–17: `sourceLink` and `issueLink` values used in the blueprint HTML.

### GitHub Pages must be set to "GitHub Actions" source

In the fork's settings (`Settings → Pages → Source`), the source must be set to **GitHub Actions**, not a branch. If it is set to a branch, the deploy step will succeed but the site will not update.

### The exposition action and binary are pinned separately

The workflow uses action commit `4f43fed3fa5a6f55ef6daf848f5a1b9dd348b0cf` and explicitly selects binary release `v4.34.0-rc2-7`, matching Lean `v4.34.0-rc2`. Both are required: a commit SHA alone makes the action download the latest binary release. The Stats reader supports this release's collected-data format **16**. When changing versions, check the reader, declaration links, and sidebar markup together.

---

## Common failure modes and fixes

| Symptom | Cause | Fix |
|---|---|---|
| `mk_all failed` | New `.lean` file not in `LeanMachineLearning.lean` | Run `lake exe mk_all` locally and commit |
| `docBlame` lint errors | Struct fields missing doc strings | Add `/-- ... -/` above each field |
| `unusedArguments` lint errors | Hypothesis in theorem signature not used in proof | Prefix with `_` or use it in the proof |
| Site not updating after successful build | GitHub Pages source not set to "GitHub Actions" | Fix in `Settings → Pages` |
| Site redirects to leanmachinelearning.github.io | `home_page/index.html` was reverted to upstream | Restore fork version of `home_page/index.html` |
| Exposition output missing after PR merge | Exposition only runs on push, not PR | Wait for the post-merge push build to complete |

---

## Local development and preview

None of the tools in this stack have hot-reload. Iteration speed depends on what you are editing.

### Leanviz declaration browser

The published browser is at https://anhhuyalex.github.io/LML/leanviz/?p=lml#/
(or `/LML/leanviz/?p=lml#/` on the repository's configured Pages host). Its map,
declaration pages, source links, project-only search and dependency navigation read
the existing compiled project and its imported dependencies. Generation does not
run Tenet's independent proof checker: the manifest has no check report and the
frontend displays **Not re-checked**. Lean's normal build and lint checks still run.
Use lowercase name queries for case-insensitive search.

Requirements: .NET 10 SDK, the project's Lean toolchain through `elan`/`lake`, Git,
Python 3, and Chrome or Chromium (`CHROME=/path/to/chrome` overrides detection).
Network access is needed to fetch the pinned tool sources and restore .NET builds.
The workflow uses the browser already installed on the Ubuntu runner.

From the LML checkout:

```bash
lake build LeanMachineLearning LMLTutorial
bash scripts/build_leanviz.sh
python3 -m http.server 8787 --directory home_page
# Open http://localhost:8787/leanviz/?p=lml#/
```

The helper fetches leanviz at
`1f80be49d0a8ee2210d62a86989f15035abcd083` and the Tenet reader at
`9bed77bdd67476d7b706c337e95ee131bc7d7c81` (version 0.12.1, which reads the `.olean` format 5 of
Lean 4.38). Both revisions are pinned in the
helper; .NET setup is pinned in the workflow. Tenet's assemblies are built from
source because this leanviz revision references local reader DLLs. Tool checkouts
and build intermediates live under `RUNNER_TEMP` (or `TMPDIR`/`/tmp` locally) and
are removed when the helper exits. Generated files stay under the ignored
`home_page/leanviz/` directory; rerunning replaces only that subtree.

The helper applies `scripts/leanviz-map-hit-targets.patch` to the temporary viewer
checkout. It pools small map tiles using their rendered pixel size. If even a pooled
tile cannot fit, its areas remain accessible in the list below the map. The upstream
UI size checks stay enabled; additional desktop and phone checks cover skewed area
counts and verify that pooling preserves navigation. Recheck this patch when updating
the leanviz pin; a patch that no longer applies fails the build.

It also applies `scripts/leanviz-responsive-labels.patch` so long module paths in
declaration lists wrap within the viewport. Homepage checks cover desktop and
500-, 390-, and 320-pixel widths, including an explicitly long LML module label.

Validation runs upstream's `check_bundle.py`, `check_page.py`, and `check_ui.py`,
plus `scripts/check_leanviz.py` checks for LML modules, the current Lean version,
and source links pinned to this checkout. The browser tests serve the assembled
website under `/leanviz/`, exercise project-only search and an LML theorem's
statement and dependency graph, and verify the repository, revision and source
lines. The helper normalizes SSH origin URLs for generated source links without
changing Git configuration. In Actions it uses `GITHUB_REPOSITORY`, so forks point
to their own sources.

The project search check also forces a reload during search. The viewer can reload
when its service worker activates, so the check restores a cleared query and waits
for the result again rather than assuming the first rendered page will stay loaded.

When updating either tool pin or LML's Lean version, rerun the full helper before
merging. After the first push deployment, open the published URL and verify the
map, an LML declaration, and its source link. PRs and manual runs validate but do
not deploy the website.

### Blueprint prose (`verso_blueprint/LMLBlueprint/`)

No Lean recompile needed — the fastest loop:

```bash
cd /jukebox/norman/qanguyen/autoform/LML
lake exe blueprint-gen --output verso_blueprint/_out/site
python3 -m http.server 8080 --directory verso_blueprint/_out/site/html-multi/
```

Edit → re-run `blueprint-gen` → refresh browser.

### Lean source (theorems, definitions)

Always validate proofs in the VS Code infoview before running any build. `lake build` with Mathlib takes tens of minutes from scratch; the `.olean` cache helps on subsequent runs:

```bash
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
```

### Exposition (interactive theorem browser)

The exposition tool has a three-step split. Steps 1–2 require Lean data and are slow; step 3 is standalone and fast, allowing iteration on site generation without re-importing:

```bash
# Step 1 & 2: only when Lean source changes
lake env "$EXPOSITION_BIN" collect --root LeanMachineLearning --data data.json
lake env "$EXPOSITION_BIN" extract --data data.json --output ./exposition-out

# Step 3: fast, iterate freely
"$EXPOSITION_BIN" build-site --data data.json --output ./exposition-out
python3 -m http.server 8080 --directory ./exposition-out
```

### Blueprint links to the source code

```bash
export PATH=/mnt/cup/labs/norman/qanguyen/autoform/.venv/bin:$PATH
leanblueprint web            # regenerates blueprint/lean_decls and blueprint/web
lake env lean --run scripts/declaration_ranges.lean LeanMachineLearning blueprint/lean_decls > ranges.tsv
python3 scripts/link_blueprint_to_source.py ranges.tsv blueprint/web
```

The lookup loads the whole library, so it needs an up-to-date `lake build` and takes a few minutes on
the cluster's network disk. Without `--repository` and `--rev`, LML's links point at `origin` and `HEAD`.

### Tutorial docs

```bash
./scripts/build_docs.sh
python3 -m http.server 8080 --directory LMLTutorial/_out/site/html-multi/
```

### Recommended edit loop

1. Validate Lean changes in the VS Code infoview before running any build.
2. Preview blueprint prose locally with `blueprint-gen` — no CI needed.
3. Run `lake lint` locally before pushing to catch `docBlame` and `unusedArguments` errors early.
4. Push to CI when Lean source changes are ready or you want the full exposition output.
5. Committing just to check output is expensive (30–60 min build). Prefer local preview for everything except the final exposition.

---

## Pre-push checklist

Run these steps in order before every push that touches Lean source. Each one catches a class of CI failure that is expensive to debug after the fact.

### 1. Verify all Mathlib imports exist on disk

The Mathlib version is pinned in `lake-manifest.json`. Module reorganizations between Mathlib releases mean a path that looks correct may not exist in the pinned version. Always check imports against the actual files under `.lake/packages/mathlib/`:

```bash
# Check a specific import — e.g. Mathlib.MeasureTheory.Integral.Bochner
find .lake/packages/mathlib -path "*/MeasureTheory/Integral/Bochner.lean"
# If nothing is printed, the file does not exist; browse the directory to find the real path:
ls .lake/packages/mathlib/Mathlib/MeasureTheory/Integral/
```

Common reorganizations that have caused failures in this repo:

| Old path (no longer exists) | Correct path in current Mathlib |
|---|---|
| `Mathlib.MeasureTheory.Integral.Bochner` | `Mathlib.MeasureTheory.Integral.Bochner.Basic` (also `.L1`, `.Set`, etc.) |
| `Mathlib.MeasureTheory.Decomposition.SignedHahn` | `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan` |
| `Mathlib.MeasureTheory.Function.L1Space` | `Mathlib.MeasureTheory.Function.L1Space.Integrable` (also `.AEEqFun`, etc.) |
| `Mathlib.MeasureTheory.Measure.GaussianOrthogonalGroup` | Does not exist in current Mathlib; remove the import (use `Mathlib.Probability.Distributions.Gaussian.Real` instead) |
| `Mathlib.Probability.Distributions.Gaussian` | `Mathlib.Probability.Distributions.Gaussian.Real` (for `gaussianReal`) or `.Basic`, `.Multivariate`, etc. |
| `Mathlib.Probability.Variance` | `Mathlib.Probability.Moments.Variance` |

A bad import in one file produces `bad import` errors in every file that transitively imports it, so a single wrong path can break the entire build.

### 2. Register new files with `mk_all`

Every `.lean` file in `LeanMachineLearning/` must appear in the root `LeanMachineLearning.lean` index. The CI enforces this with `mk_all-check: true`. After adding or deleting any file:

```bash
cd /jukebox/norman/qanguyen/autoform/LML
lake exe mk_all
git add LeanMachineLearning.lean
```

### 3. Fetch the Mathlib cache and build locally

A full build from scratch takes tens of minutes. The `.olean` cache makes it fast:

```bash
lake exe cache get
lake build
```

Tau Ceti's compiled files can be downloaded too, instead of compiled. This is worth it after a Tau Ceti bump, or when new code imports Tau Ceti modules that were not built yet:

```bash
lake cache get --package=TauCeti --mappings-only
LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build
```

Lake keeps its cache in the toolchain folder (`~/.elan/toolchains/<toolchain>/lake/cache`) unless `LAKE_CACHE_DIR` says otherwise, and copies the Mathlib outputs there as well (about 1 GB per 1,000 modules). With an old `libcurl` (seen with `libcurl/7.76.1` on Red Hat 9), `lake cache get` fails with `curl produced invalid JSON output`, because that `curl` writes `"http_connect":000`. Point the `CURL` environment variable at a wrapper that replaces `000` by `0` in what `curl` writes to standard error.

Fix all errors before pushing. Warnings about `sorry` are acceptable (CI treats them as warnings, not failures), but import errors and type errors will fail the build.

### 4. Run the linter

```bash
lake lint
```

The two linter errors most likely to appear in new files are `docBlame` (struct fields missing doc strings) and `unusedArguments` (hypothesis in signature not referenced in proof body — prefix with `_` to silence). See the *Linter requirements* section above for details.
