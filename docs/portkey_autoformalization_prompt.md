You are formalizing, in Lean 4 and Mathlib, Krzakala–Zdeborová, *Statistical physics of inference*
(Chapters 1–8, the blueprint chapter
[`blueprint/src/chapters/inference_zdeborova.tex`](blueprint/src/chapters/inference_zdeborova.tex), the plan
[`docs/Zdeborova_plan.md`](docs/Zdeborova_plan.md), whose sections "Chapter 7" and "Chapter 8" are the status). The source text is
`/Users/qanguyen/Documents/obsidian/Zdeborova Statistical Physics source text.md`.

Work on the repository, not just a report. First explain in your own words, comprehensibly for a human, what you need to do; then execute. The tasks below are ordered; quality comes before new mathematics. Make substantial progress, and leave every finished step sorry-free, built, linted and in the blueprint. Reuse prior work: search this repository, Mathlib and Tau Ceti before writing a helper (see the two search sections below). Write every declaration to Tau Ceti's conventions (section "Conventions", first block): LML code is meant to move into Tau Ceti, and where an LML rule and a Tau Ceti rule differ, Tau Ceti's wins.

## How to use OctoSearchLean (semantic search over Lean declarations)

`OctoSearchLean` takes two arguments, both required: `query` (a non-empty string) and `scopes` (a non-empty array of strings; an empty array or a missing `scopes` is an error). It returns the hosted Octo result as JSON (declaration signatures, modules and GitHub links, truncated if long). One call = one query.

* **Scopes.** Use `["repo:anhhuyalex/LML"]` for almost everything: that scope searches this repository AND automatically attaches Lean core, Batteries and Mathlib, so one call finds both our lemmas and Mathlib's. Use `["mathlib"]` to search Mathlib only (when you suspect the result is not in the repo, or the repo hits drown out Mathlib), and `["repo:anhhuyalex/LML"]` alone to look for our own earlier work. Do NOT invent scope names such as `repo:leanprover-community/mathlib4`. Other scopes exist (`core`, `batteries`, `physlib`, `cslib`) but you rarely need them.
* **Queries.** Octo is a semantic (embedding) search: describe what the declaration says or does in one focused sentence of mathematical words, not a guessed identifier or a Lean snippet. Good: `{"query": "integral of a product of independent functions equals product of integrals", "scopes": ["repo:anhhuyalex/LML"]}`; `{"query": "Gibbs measure tilted by Hamiltonian, derivative of expectation along Gaussian interpolation", "scopes": ["repo:anhhuyalex/LML"]}`. Bad: `"theorem foo"`, a whole proof goal pasted in, or three unrelated ideas in one query. If the first query is off target, rephrase with different words (the object, the hypothesis shape, the conclusion shape) and try 2-4 variants before reporting that the search found no useful match; an empty search is not proof that no lemma exists.
* **When to search.** BEFORE writing any new helper lemma (is it already in the repo or Mathlib?), when you know the mathematical statement or the API behaviour you want but not the name, and when auditing for duplicates or generalizations during a refactor. When you already know a name, use the `Grep` tool or `grep -rn` instead, it is exact and instant.
* **Limits (important).** Octo searches the PUBLISHED index of the repository, not your working tree: declarations added or renamed since the served revision may be missing or stale, and the indexed Mathlib may differ from the local checkout. Record the served revision/version when available rather than assuming a fixed index age. So: (1) use `Grep` or `grep -rn` over `LML/LeanMachineLearning/` to find recent repository work and to confirm every Octo hit; (2) open the referenced source with `Read` and check the exact signature and hypotheses; (3) confirm that the declaration works in the local proof before relying on it. Use it in the proof and check the file, or use a small `lake env lean` scratch check when you only need its type. Treat every result as a lead, never as a fact.
* **Reporting.** In the final report cite the concrete Octo queries that mattered and what they returned (a found lemma that you reused, a statement for which neither search nor local inspection found a reusable proof, a generalization you made because of a hit), and say clearly if the tool failed or returned nothing useful.

## How to search Tau Ceti (LeanExploreSearch and MathlibSearch)

LML depends on Tau Ceti (`TauCetiProject/TauCeti`), a large library of probability, statistical physics, analysis and algebra built on Mathlib. Its checkout, at the tag that `lakefile.toml` pins, is `LML/.lake/packages/TauCeti/`. Octo does not index Tau Ceti, so `OctoSearchLean` never finds it. Use these two tools instead:

* **`LeanExploreSearch`** is a semantic search through LeanExplore (leanexplore.com). Arguments: `query` (required), `packages` (default `["TauCeti"]`; `["TauCeti", "Mathlib"]` searches both) and `limit` (default 8, at most 20). Write the query as for Octo: one focused sentence saying what the declaration states. Good: `{"query": "Gibbs measure of a potential on a finite configuration space"}`, `{"query": "Gaussian integration by parts for a centered Gaussian vector with covariance matrix"}`. The service is shared and rate limited: the tool waits for its turn, and repeated queries come from a cache.
* **`MathlibSearch` with `"package": "TauCeti"`** is an exact text search (ripgrep) of the pinned Tau Ceti sources. Modes as for Mathlib: `name` (declaration names), `type` (statements) and `content` (anything). Use it when you know a name or a phrase, and to confirm a LeanExploreSearch hit. `Grep` and `rg` over `LML/.lake/packages/TauCeti/TauCeti/` work as well. Tau Ceti declarations live in the namespace `TauCeti`, so search for `gibbs`, not `TauCeti.gibbs`, when you look for a definition line.

**When to search Tau Ceti.** Every time you would search Mathlib: before writing any new general lemma (and always before adding to `ForMathlib/`), before defining a new object (a Gibbs measure, a spin configuration, an overlap, a Gaussian vector, an exchangeable array), and when you know what a result says but not where it lives. Tau Ceti often has what Mathlib lacks; for example, Mathlib has no group schemes of its own, while Tau Ceti has `TauCeti.GroupScheme.constant`.

**Checking a hit (important).** The LeanExplore index is built from an older Tau Ceti revision than the one LML pins, and Tau Ceti changes every day. The tool therefore marks each hit:

* `present at the pinned revision`: the module file exists in `LML/.lake/packages/TauCeti/` and contains the name. This is still a text check. Open the file with `Read` and check the exact statement, hypotheses and namespace before relying on it;
* `NAME NOT FOUND` or `MODULE NOT FOUND`: the declaration was renamed, moved or removed since the index was built. Look for its new name with `MathlibSearch` (package `TauCeti`) on a distinctive word of its statement; never cite or import a name you have not found in the checkout.

**What to do with a Tau Ceti result.**

1. If it states what you need, or something more general from which your statement follows, use it: add `public import TauCeti.<Module>` (the module named by the hit) and apply it. Do not copy Tau Ceti's proof into LML.
2. The first build of a Tau Ceti module compiles it and its Tau Ceti imports from source; for most modules this takes a minute or two. Then build the root module `LeanMachineLearning`.
3. **When LML already has the same result** (the same name, or the same statement under another name), keep one copy. If Tau Ceti's statement is at least as general, delete the LML declaration, use Tau Ceti's at every caller, and replace the name in `blueprint/lean_decls` and in the TeX `\lean{}` lists. If the LML statement is strictly more general (fewer or weaker hypotheses), keep it, give it a name that differs from Tau Ceti's, and add a row to [`docs/TauCeti_improvement_candidates.md`](docs/TauCeti_improvement_candidates.md). Never edit Tau Ceti's checkout and never work around a clash with `_root_` tricks.
4. If the Tau Ceti result is a special case of what you need, prove the general statement in LML, derive nothing twice, and record the pair in `docs/TauCeti_improvement_candidates.md`.
5. If nothing fits after 2–4 rephrased queries in LeanExploreSearch and a text search, say so in the report with the queries you tried.

**Reporting.** List the LeanExploreSearch and Tau Ceti text queries that mattered, the hits you used or rejected (with the reason: wrong hypotheses, not at the pinned revision, name clash) and every Tau Ceti import you added. Say clearly if the service was unavailable.

## Traps

1. **Compile every new file before moving on** and register it in `LeanMachineLearning.lean` as soon as it exists. The root build and lint skip files absent from that list. If other sessions have unfinished files in the tree, do not run `lake exe mk_all`: insert your line by hand in sorted position. `lake exe mk_all --check` is always safe.
2. **Imports.** A plain `import` is not re-exported by the Lean module system: use `public import` for everything a downstream file needs (a missing one causes silent dot-notation misresolution).
3. **Heartbeats.** Type the binders of long lambda arguments and give maps explicitly when composing measurability or continuity with a long integral. See `papercuts.md` for notation and tooling issues.
4. **Changed signatures.** After removing a hypothesis or making an argument implicit, run the full build and `lake lint`: callers can then have hypotheses that became unused.
5. **Blueprint citations.** Check that each `\uses` and `\ref` in a proof names the node whose declaration the Lean proof uses, with the same rate and hypotheses. A `K/√(N+1)` corollary was once cited for a `K/(N+1)` bound.
6. **Scratch files in `/tmp` are volatile and invisible to Slurm jobs.** Keep snippets worth reusing in `docs/review_snippets/`, and delete each one when its result is in the library.
7. **Test the statement before the proof.** For each lemma in the plan, check the statement and its first application in a scratch `module` file (small `lake env lean` run with narrow imports; `import Mathlib` takes minutes). The plan's lemma names and argument orders are proposals.
8. **Boundary cases.** Check `N = 0` and `N = 1`, `γ = 0`, empty replica or clause sets, and the case `p > N` before relying on a statement; Lean's total operations (`x / 0 = 0`, `⨅` over an empty set) can make a false statement look provable.
9. **Blueprint dependency graph.** A `\uses` cycle makes the blueprint CI crash with `RecursionError`. For example, a special-case theorem must not `\uses` a general theorem that `\uses` it. A `\uses` target with the wrong prefix (`thm:` for a `prop:` label) fails with "Label could not be resolved". After every `\uses` edit, run `python3 scripts/check_blueprint_uses.py` from `LML/`; it must print OK.
10. **Name clashes that `lake build` does not see.** Under the Lean module system, a file sees only what it imports, so LML and Tau Ceti can both declare `Finset.foo` and every file still builds. Whatever loads the whole library at once fails: `lake lint`, `checkdecls` and the blueprint's source-link step stop with "environment already contains `Finset.foo`". CI failed this way on 2026-12-21 (`Matrix.mul_mul_transpose_apply`). Identical duplicates pass, but are still duplicates. Before adding a declaration in a Mathlib or Tau Ceti namespace, `grep -rn "theorem foo\b\|lemma foo\b\|def foo\b" .lake/packages/TauCeti/TauCeti` for its name. The `simpNF` linter also rejects an LML `@[simp]` lemma that a Tau Ceti simp lemma already proves (`card_finPairs`, the same day): delete the LML lemma.
11. **Shared build tree.** Other sessions may build at the same time. If an error says an `.olean` file "does not exist" or a header "failed to load" in a module you did not touch, that is a build race, not a code error: wait and rerun; do not edit that module. Run Lake with `GIT_CONFIG_GLOBAL=/dev/null` so that it does not rewrite the package remotes.

## Tasks for the next runner

### Krzakala–Zdeborová, Chapters 1–8 (first priority)

**Goal for this runner (standing instruction of the user, verbatim in substance).** Finish the tasks up
to the end of Chapter 8 of the source text (lines 4081–4618 of the source file: 8.1 the spike-Wigner and
spike-Wishart models, 8.2 the posterior as a partition sum, 8.3 the replica computation, 8.4 the rigorous proof by
Guerra interpolation, 8.5 Exercises 8.1–8.2). As you work, search the repository for opportunities to unify the
new code with the existing code, to avoid redundancy and to improve readability, maintainability, elegance and
generality. Use the Octo tool with scopes `["repo:anhhuyalex/LML"]`; reuse prior work; identify refactoring
opportunities and generalize lemmas when easy. Run Octo searches for duplicates and write generic helper lemmas and
generic theorems; **this takes priority over pressing on with the source text.** For every theorem you write, ask
whether concrete types (`ℝ^N`, `Fin N`, `volume`, a model Hamiltonian) can be replaced by general Mathlib objects
and whether each hypothesis can be removed or weakened; do it when the proof allows, otherwise record in the plan
what was kept and why (for example, no caller, or a numeric constant depends on it). A more beautiful, elegant and
insightful library takes precedence over an unreadable, uninsightful formalization. Note every duplicated lemma or
`have` that can be generalized and add it to the plan's to-do list.

**Where things stand (22 December 2026).** Chapters 1–7 are formalized and `origin/main` is merged. The full
`lake build`, `lake lint`, `checkdecls`, `mk_all --check` and both blueprint scripts passed at the last check
(before the files listed under "added since"); nothing is committed by us. **Chapter 8 is about two thirds done.**
Proved: the lower half of the theorem (`scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ`,
`Gaussian/SpikeEndpoints.lean`), the interpolation engine (`SeparableChannel.lean`, `SpikeGuerra.lean`,
`TwoReplicaOverlap.lean`), L7 (`SpikeModel.lean`), and now most of the upper bound at a **fixed hidden signal `x₀`**.
Added since the last status (all compile, registered, lint-clean unless marked):
`SpikeBin.lean` (`integral_separableLogZ_spike_restrict_le`: one bin), `SpikeBins.lean`
(`integral_separableLogZ_spike_restrict_le_signed`: a bin of either sign, by reflecting the hidden signal;
`integral_separableLogZ_spike_le_of_bins`: a finite cover of the prior by bins gives `E_z log Z_B(x₀) ≤ B + log|κ|/t + (∑_k (A C)²) t`),
`SeparableChannelCover.lean` (`Measure.le_sum_restrict_of_ae_mem`, `integral_separableLogZ_le_of_cover`, generic),
`SignalConcentration.lean` (`integral_log_integral_exp_gaussianSignalEnergy_le_of_cover`), `ScalarChannelMismatch.lean`
(**the negative-overlap step, done:** `integral_log_scalarChannelZ_le_of_prior` is a Gibbs inequality, and
`integral_log_scalarChannelZ_neg_le` bounds the reflected scalar term by `Φ_den`; so the reflection is *not* the
symmetric case, the mismatch is paid for by Jensen), `Moments/SubGaussian/HoeffdingLogSumExp.lean` (Hoeffding for sums of
i.i.d. bounded coordinates and the expected log-sum-exp over finitely many such sums), plus
`separableLogZ_restrict_le`, `integral_separableLogZ_site_eq_sum`, `integral_sum_integral_log_scalarChannelZ_eq`,
`integrable_log_scalarChannelZ_gaussian`. Read the section "Chapter 8" of [`docs/Zdeborova_plan.md`](docs/Zdeborova_plan.md) and the
detailed [`docs/Zdeborova_L5_plan.md`](docs/Zdeborova_L5_plan.md) (including "Octo findings of 2026-12-22").
`VerifyRepository` has not been run (the tool was unavailable).

1. **Audit the last 10 commits (before new mathematics).** Read the plans, then for the last 10 commits (a) check
   conformance with the plan and look for unification and reuse (Octo, Tau Ceti), including the `have` blocks;
   (b) check generality: concrete types and hypotheses that can be replaced or weakened; (c) check that no Lean
   hypothesis is something the book derives (the "Audit rules" at the end of the Chapter 8 plan section).
   Record the results in the plan ("Audit of the commits of <date>") and fix what is easy.
2. **Small refactors and duplicates** (search Octo/`rg` first; if a cleanup is not shorter, record why): rederive
   `hasDerivAt_scalarChannelFreeEntropy` from `hasDerivAt_separableFreeEntropy`; extract the cavity-path boilerplate
   (`hRint/hRcont/hRb/hRz`) shared by `VectorSpins/FreeEnergy/{LogPartition,Stationarity}.lean` and `SeparableChannel.lean`;
   use `integrable_of_measurable_bound` in `SignalChannel.lean` and the `VectorSpins` files; state the mismatched-prior
   Gibbs inequality once for the vector channel (`Channel.lean`, `gaussianChannelZ`) and derive the scalar case
   (see the plan's Octo findings of 2026-12-22).
3. **L5, the upper bound (remaining work packages P5–P7 of [`docs/Zdeborova_L5_plan.md`](docs/Zdeborova_L5_plan.md)).**
   What is left is the assembly over the hidden signal and the limit:
   (a) **Bound on the scalar term** `|∫ ω, log scalarChannelZ μ s (√s a + ω) ∂N(0,1)| ≤ 3 s R²/2 + √s R` for `|a| ≤ R`
   (from `scalarChannelZ_mem_Icc` and `∫|ω| ≤ 1`; a draft is in the previous runner's scratch, rewrite it): this gives the
   interval `[lo, hi]` that `integral_log_sum_exp_sum_comp_le` (Hoeffding) needs.
   (b) **Bins.** Build the cover by pulling back a partition of `Icc (−R²) (R²)` by the clamped overlap
   `x ↦ (∑ᵢ x₀ᵢ xᵢ)/N`, using `exists_partition_edist_le_of_totallyBounded` (`TransportCostEmpiricalLLN.lean`) and
   intersecting with the cube `{|xᵢ| ≤ R}` (do not write a `Nat.floor` grid); the number of pieces depends only on `ε`.
   The per-bin hypotheses of `integral_separableLogZ_spike_le_of_bins` (`hbin`, `hcover`, `hB`) must be discharged;
   choose `σ b = ±1` as the sign of the bin centre.
   (c) **Average over `x₀ ~ μ^N`.** Combine `integral_separableLogZ_spike_le_of_bins` (at `B(x₀) := log ∑_b exp c_b(x₀)`),
   then `integral_log_sum_exp_sum_comp_le` with `ψ_b(a) = ∫ ω, log scalarChannelZ μ (λσm) (√(λσm) σ a + ω)`,
   `d_b = −λNm²/4 + λNε²/2 + λR⁴/2`, and the means `∫ ψ_b ≤ Φ_den(λ|m_b|)` (`integral_sum_integral_log_scalarChannelZ_eq`
   for `σ = 1`, `integral_log_scalarChannelZ_neg_le` for `σ = −1`). Relate the left side to
   `∫ x₀ ∫ ξ log spikeWignerZ` via `separableFreeEntropy_pairs_eq`/`integral_separableLogZ_elim_zero_right` and the a.e.
   clamp (`separableLogZ_congr_ae`), as in `SpikeEndpoints.lean`. Result to state (finite `N`, any `t ∈ (0, 1]`):
   `(1/N) E log Z_B ≤ S + λε²/2 + (explicit terms in log K, R, λ, t)/N`, where `S` is any real with
   `Φ_den(λm) − λm²/4 ≤ S` for all `m ∈ [0, R²]` (hypothesis, not a `sSup`).
   (d) **`limsup`.** Take `t = 1/√N`, let `N → ∞`, then `ε → 0`; this gives `limsup (1/N) E log Z_B ≤ S`.
   Expected size of what is left: 400–600 lines; keep every file under 1000 lines and every proof under 50; put
   model-independent parts in `ForMathlib` and say in the plan what stays spike-specific. If a step fails, record the
   obstruction in the plan instead of assuming a result.
4. **L6.** The limit theorem `(1/N) E log Z_B → sup_{m ≥ 0}[Φ_den(λm) − λm²/4]` for `ι = Fin (N+1)` from L5 and the
   lower bound; stationarity `m = E x² − MMSE(λm)` from `hasDerivAt_scalarChannelFreeEntropy`; Exercise 8.1 (a, b) for
   the Gaussian prior as an exact scalar-channel statement (`m = 1 − 1/λ` iff `λ > 1`; the Gaussian prior is
   unbounded, so it does not go through the bounded-prior theorem; say so in the remark). Simulations and numerical
   parts of Exercises 8.1–8.2 are not formalizable: record them.
5. **L8 and verification (after each of L5, L6 and once at the end).** Blueprint nodes for L5 and L6, update the
   comparison remark (bounded prior; bins and a sub-Gaussian maximal inequality instead of the `δ`-function and the
   Laplace step; explicit finite-`N` error), `lean_decls`; then the full `lake build`, `lake lint`,
   `lake exe checkdecls blueprint/lean_decls`, `lake exe mk_all --check`, both blueprint scripts and `xelatex`
   (output to a scratch directory). Then call `VerifyRepository` if it exists in your session. Report with
   Q1–Q5 lines, the Octo queries, the git revision, and what remains open.
6. **G30: recheck after each merge** with `origin/main` (duplicates of our lemmas in Statlib, the pinned
   Tau Ceti and Mathlib; renamed lemmas in blueprint `\lean{}` lists). Search the other way too: new
   Tau Ceti results that make one of our `ForMathlib` lemmas redundant.
7. **Tau Ceti conventions on the new files** (module docstrings with `## Main results`, Q1–Q5 lines for the report,
   a row in `docs/TauCeti_improvement_candidates.md` for each LML lemma strictly more general than Tau Ceti's) and
   on the Chapter 6 files (`Potts*.lean`, `RegularZeroField.lean`, `FixedCardinalityTransfer.lean`, `RandomSum.lean`,
   `Dynamics/FixedPoints/Limit.lean`).
8. **Optional leftovers of Chapter 7 (only if 1–7 are done).** The Gauss–Bernoulli posterior (`Posteriors.lean`)
   from `ρ ∈ (0, 1)` to `ρ ∈ [0, 1]` (endpoint cases as separate corollaries: the printed formula divides by
   `1 − ρ`); `IMMSE.lean` from a bounded prior to a finite second moment (truncation; no caller needs it, so only if
   short; Chapter 8 would also profit); the free-entropy limit for fields `f ≥ 0` and any field law
   (`rem:inference-zk:bethe-limit-scope`).

The standard for every step is the "Every theorem you add or touch" rule below: before writing a lemma,
search with Octo (`["repo:anhhuyalex/LML"]`), LeanExploreSearch and `rg` over Tau Ceti; ask whether `ℝ^N`,
`Fin N`, `volume` or a model Hamiltonian can be replaced by a Mathlib object; if not, record in the plan what
was kept and why.

### M14 (second priority)

Before writing Lean, read the plan's sections "Status of the Lean work" (file map and declaration names)
and "Open: the limit theorem". Paper line numbers: Section 5, the upper bound, starts at line 1527 (the
enriched model at 1549, Lemma 5.2 at 1647, Lemma 5.3 at 1684, Lemma 5.4 at 1767, Lemma 5.5 at 1856, Lemma
5.6 at 1958); Lemma 4.6 is at 1202, Lemma 4.7 at 1318, Section 6 at 2052, Section 7 at 2479, Section 8 at
3054. The other papers of the plan are PDFs in the same folder.

**Where things stand (M14, 18 December, commit `3924accb`).** Sections 2 and 3 of the paper are
done, as are Lemmas 4.6 (one field), 4.8 and 8.1. Section 5 (the upper bound) is in four files of
`SpinGlasses/Perceptron/ParisiFormula/`:
- `EnrichedModel.lean`: the enriched model with a finite set `L` of cascade leaves and fixed leaf
  weights: Lemma 5.2 for fixed weights, (5.7), (5.8), the minimizer, (5.12), and the
  Ghirlanda–Guerra defect bound at one parameter `abs_enriched_ghirlandaGuerra_defect_le`
  (Lemma 5.5; it needs a finite state space).
- `CascadeEnrichedModel.lean`: the same averaged over `cascadeLaw(ζ)` with weights normalized on `L`
  (`cascadeTruncatedMeanLogPartition`), the derivatives, the comparison functional
  `cascadeComparisonFunctional` of (5.9) and its face bounds ((5.11), and `t = 0` with the paper's
  entropy `S_I`).
- `CascadeTruncationLimit.lean` (new): the full tree `Fin r → ℕ` (`FullTreeIndex`,
  `FullFieldDisorder`, `FullPerturbDisorder`, `fullLeafEnergy`) with measure-preserving
  restrictions to each finite `L`, and the limits as `L ↑ ℕ^r` of the mean pressure
  (`tendsto_cascadeTruncatedMeanLogPartition`), of every bounded Gibbs average of finitely many
  replicas (`tendsto_cascade_integral_gibbs_replica`; this covers the tree-overlap indicators and
  the `h`-derivative), of the `t`-derivative (`tendsto_cascade_time_derivative`) and of the `L¹`
  deviations (`tendsto_integral_abs_enrichedLogPartition_sub_mean`).
- `FullCascadeInvariance.lean` (new, **unfinished**): the last run hit the usage limit while
  writing it. It is not in `LeanMachineLearning.lean` and has never been compiled. It splits the
  full-tree disorder into a root mark and independent vertex marks with law
  `labelLaw(fun _ => vertexMarkLaw N)` (`assembleFullDisorder`) and states the exact (5.5) for the
  full cascade, `fullCascade_treeOverlap_ge_eq`, from the tilted-cascade invariance
  `integral_tilted_cascade_overlap_ge` (`ParisiRecursion.lean`, proved). Its module docstring also
  announces Lemma 5.2 for the full cascade, `variance_fullCascade_logPartition_le`, which is not in
  the file.

The merge clean-up list M1–M17 of `LML/docs/Zdeborova_plan.md` and the wrapper removal are done.
Open: finishing `FullCascadeInvariance.lean`, the choice of `L_N`, Proposition 5.1, Sections 6 and
7, and the limit theorem. The reports of the last runs are in `docs/agent_reports/20261218_1*.md`.

1. **Finish `FullCascadeInvariance.lean`.**
   - Compile it (`lake env lean` on the file, then `lake build` of the module); fix the errors;
     register it in `LeanMachineLearning.lean` by hand in sorted position; add a blueprint node
     and `lean_decls` entries.
   - Conventions: the statement of `fullCascade_treeOverlap_ge_eq` has `let PF := …` (no `let` in
     statements; write the measures out or use the scoped notations `fullFieldLaw[r, N]`, …). The
     proof contains a general Fubini step `hfubini2` for three probability measures and a bounded
     integrand: search Mathlib (`integral_prod_symm`, `integral_integral_swap`) and, if it is not
     there, make it a lemma in `ForMathlib/MeasureTheory/`. Split proofs longer than about 80 lines.
     Check `vertexMarkLaw` against the thin-wrapper rule.
   - Faithfulness: the paper builds the hierarchical field and the perturbations from independent
     **vertex increments** (paper lines 1575–1595; the field has covariance `h_{γ∧η}` from a root
     increment of variance `h_0` and vertex increments of variance `h_i − h_{i−1}`). Check that
     `assembleFullDisorder` is measure preserving onto the law used in `CascadeTruncationLimit.lean`,
     so that the (5.5) proved here is about the same model as the limits there. If the two models
     differ, record it in `sec:pp:errata` and fix the definitions rather than adding a hypothesis.
   - Then prove Lemma 5.2 for the full cascade (paper line 1647): the variance of the full-cascade
     log-partition function over all the disorder is at most `C_H N` uniformly in `h_r ≤ H`. Use
     `variance_prod_eq` (law of total variance), `variance_enrichedLogPartition_poisson_le` for the
     pattern part, and `memLp_two_and_variance_log_tsum_cascade_mul_le` (`ParisiRecursion.lean`)
     for the cascade part. Do not bound the cascade term by a maximum over leaves. Either prove the
     announced `variance_fullCascade_logPartition_le` or correct the module docstring.
2. **Choose `L_N`.** For each `N` and each parameter in the compact box, the limits of
   `CascadeTruncationLimit.lean` give a finite `L_N` with all truncation errors below `1/N`: the
   mean pressure and its derivatives, the `L¹` deviation (Lemma 5.2 up to `1/N`), and the tree-overlap
   law ((5.5) up to `1/N`). Uniformity over the box is needed where the minimizer is chosen after
   `L_N`; if pointwise limits are not enough, use equicontinuity in the parameters (the derivative
   bounds are uniform) or choose the minimizer first and record the order of choices in the plan.
3. **Proposition 5.1.** Follow the paper from line 1538 (the statement) to the paragraph "Proof of
   Proposition 5.1" at line 1986. At the minimizers of `cascadeComparisonFunctional` for `L_N`, apply
   `abs_enriched_ghirlandaGuerra_defect_le`. Extract a limit of the joint arrays with
   `exists_tendsto_exchangeable_arrays` and get the identities with `ghirlandaGuerra_prod_of_tendsto`.
   Lemma 5.6 is `GhirlandaGuerra.map_prodMk_eq_of_monotoneOn`. Finish with
   `integral_spin_mul_indicator_tree_ge_eq_tail_integral` and
   `monotonePathRecursion_le_stepPathRecursion_of_forall_node`. An average over the perturbation
   parameters cannot replace the minimizer.
4. **Remaining audit items, as time allows.** The plan's section "How the code should be written",
   entry "Audit of the runner commits of 18 December", lists items 4 (rest), 6, 10, 11, 12 and 13 as
   open. The most useful: 10 (move the model-free lemmas out of the perceptron files, for example
   `truncatedCascadeWeight` and the cascade-weight integrability lemmas to `RuelleCascade/`), 12
   (split the proofs of 140–250 lines) and 11 (derive `tendsto_integral_neg_log_sum_cascadeWeight`
   from `integrable_log_tsum_and_tendsto_integral_log_sum`). For each, fix it or record why it was
   kept. Do not let this delay tasks 1–3.
5. **Afterwards:** Lemma 4.7 for several observables and Section 6, then Section 7, the limit
   theorem (the planned Lean statement is in the plan), and the M12 stages.

The audits set a standard for every step: never assume what the paper derives (an earlier lemma
assumed the bound that the paper gets from the definition of `S_I`), and never require more of a
parameter than the paper's choice satisfies (`b q > 0` for every `q` excluded the paper's weights).

**Traps in M14.**
- The paper is unrefereed and partly AI-generated. Check every step on paper before formalizing it.
  Record each gap or correction as a remark in the blueprint section `sec:pp:errata`, which stays
  last in the chapter.
- In `FiniteFreeEnergy.lean` the name `ω` clashes with the `ContDiff` scoped notation; use `ξ`/`Ξ`.
- Cascades are given by their laws (`cascadeLaw(ζ).prod labelLaw(τ)`). Never construct Poisson
  blocks by hand; reuse `poissonMeasure` and the lemmas in `ForMathlib/Probability/Distributions/Poisson/`.
- Keep the plan's list "Kept less general, and why" up to date.
- The usage limit can end a run without warning (it left `FullCascadeInvariance.lean` uncompiled and
  unregistered). Compile and register a new library file in small steps, and keep its module
  docstring in step with what is actually proved.

**Other open work, only if M14 is blocked.**
- Talagrand Chapter 7: consolidation and the Poisson formulas (7.9)–(7.10). See the
  [follow-up plan](docs/SpinGlasses_Talagrand_AssignmentProblem_remaining_results_plan.md#9-audit-of-the-december-15-commits);
  the faithfulness traps are in section 7.2 of the Chapter 7 plan. Never formalize the printed (7.13).
- Krzakala–Zdeborová, random field Ising model: the first section of
  [`LML/docs/Zdeborova_plan.md`](LML/docs/Zdeborova_plan.md) (A9–A12), and the optional
  generality item M18 at the top of its "To do".
- Panchenko: the to-do list in section 7 of
  [the plan of Chapter 4](docs/SpinGlasses_Panchenko_Chapter4_formalization_plan.md).
- Talagrand Chapters 5 and 6: the optional items in the plans of those chapters.

For every step:
- update the plan you worked on (for M14, the status table and the file map of `LML/docs/M14_M12_perceptron_AT_line_plan.md`, with declaration names and exact hypotheses);
- update the blueprint chapter, with the four-question comparison remark for new source-facing theorems (for M14, compare with the paper in place of the book);
- update `blueprint/lean_decls`, and run `python3 scripts/check_blueprint_decls.py` (with Lean) after a declaration is deleted or renamed;
- build the root module `LeanMachineLearning`, not only the changed files: two files can declare the same name;
- report what remains open.

Prefer importing a Tau Ceti module to copying its code (see "How to search Tau Ceti" above). Tau Ceti code may be copied only when an import is impossible (for example, because of a name clash), and only with the docstring and blueprint citations described in the audit.

### Inference notes, Section 1.2.3

For Krzakala–Zdeborová work, use the [inference plan](docs/Inference_Zdeborova_formalization_plan.md#5-section-123-the-real-gärtnerellis-theorem).
The finite-dimensional open- and closed-set bounds and compact rate sublevel sets are implemented,
including a possibly proper effective domain with steepness for the lower bound.
The probability proof shares signed coordinate tests and the tilted-CGF identity.
The convex-analysis proof uses the subgradient sum rule and the bound on derivatives along
an interior segment in `ForMathlib/Analysis/Convex/Subgradient/Deriv.lean`.
Use open-set lower bounds for Section 1.2.3 and the existing lattice fibre theorem for (1.8).

### Blueprint proof-writing guidance

For calculation proofs, use the proofs of the perceptron chapter as the model:
1. Name the objects once (`Write ... for ...`), then give numbered steps (`\emph{Step 1 (what is done).}`) each followed by a `\[ ... \]` or `align*` display; the words between displays say only why the next line follows (which lemma, which inequality).
2. Start from the displayed formula in the Lean statement or its docstring; do not invent a computation the Lean proof does not do. If you are not sure of a coefficient, check the Lean lemma (`grep` the name in the `\lean{...}` list) before writing it.
3. Keep `\leanok`, `\uses`, `\lean`, `\talsource` accurate, and record differences from the book in a remark.
4. ASCII only; use `\left(\begin{smallmatrix}...\end{smallmatrix}\right)` (not `psmallmatrix`); no new packages.
5. After each batch check that `\begin{proof}` and `\end{proof}` counts agree, `\[`/`\]` counts agree, and braces balance (a short Python count is enough); then render with `PATH=/mnt/cup/labs/norman/qanguyen/autoform/.venv/bin:$PATH leanblueprint pdf` from `LML/` (it needs no `lake`, so it is safe next to a build) and fix every overfull box and undefined reference that comes from your lines. Report which labels were converted.
6. The `spinglasses_talagrand*.tex` chapters are also converted to Typst by `LML/book/talagrand/tex2typ` (book CI), which accepts only what it knows.
   - *Displayed math:* `\[ ... \]` or `align*`. Not `equation`, unstarred `align`, `multline(*)`, `gather(*)` or `$$`; split a long formula over lines with `align*` (`&` on the first line, `&\quad` on the continuation lines).
   - *Inside math:* `aligned`, `cases`, `smallmatrix` and `pmatrix` work.
   - *Block environments:* the theorem-like environments, `proof`, `itemize`, `enumerate`, `center`, `table`, `tabular`.
   - *Text:* write `Section~\ref{...}` (not `\S`); no `\allowbreak`, `\linebreak` or other layout commands; never nest `$...$` inside `\text{...}` in math (name the object, e.g. `E_j`, and explain it in prose). Before reporting, run from `LML/`: `PYTHONPATH=book/talagrand /mnt/cup/labs/norman/qanguyen/autoform/.venv/bin/python3 -m unittest discover -s book/talagrand/checks -p 'check_*.py'` (Python 3.11 is needed for `tomllib`) and fix every failure that comes from your lines.

Proofs that are structural (a definition unfolded, a case split, a citation of another lemma) stay as prose.

### Common verification and status updates

**The working tree is committed and pushed automatically**, at any moment, and CI builds the whole library. A file that does not compile when the snapshot is taken breaks CI for everyone: this happened four times on 2026-12-14 (a half-written `FreeEnergy.lean`). So develop new proofs in a scratch `module` file outside `LeanMachineLearning/` and move them into the library only once they compile; when you edit a library file in place, keep every saved state compiling and free of `sorry`.

Verification has three levels. Run the full build and the full lint only at the last level. Most of their time goes to checks that scan the whole library whatever the size of the change. On 2026-12-21, Tau Ceti's `lake lint` took 11 minutes on a three-file change, and only 40 seconds of that was the Lean linters on the changed files. Each full run also blocks every other build in the same tree.
- *After each edit (10 to 30 seconds):* `lake build <the modules you touched>` (this also rebuilds what they import), or `lake env lean` on a scratch file. Also run the 100-character check (`LC_ALL=C.UTF-8 awk 'length > 100 {print FILENAME ":" FNR}' FILE`) and the name-clash grep of trap 10 for each new name.
- *When a group of lemmas or a commit is finished (seconds):* run the Lean linters on the changed modules only. In LML, that is `lake lint -- <Module> <Module> …` (5 seconds for one module; note the `--`). In a Tau Ceti worktree, it is `bash scripts/local-checks.sh environment` (15 seconds), plus `bash scripts/local-checks.sh dot-notation` (about 1.5 minutes) when you introduce a new namespace. Also run `#print axioms` for the main results and new shared lemmas, `python3 scripts/check_blueprint_uses.py`, `python3 scripts/check_blueprint_decls.py --no-lake`, and the book checks if you touched a `spinglasses_talagrand*.tex` chapter.
- *Before a push or a pull request, and after a rebase:* the full checks. In a Tau Ceti worktree, these are `lake lint` and the two halves of `lake test`. A local `lake test` fails with "no `.olean` for …" unless the whole library is built, so run `bash scripts/local-checks.sh axioms` and `bash scripts/local-checks.sh module-system --scoped --modules FILE` (FILE lists the changed modules, one per line) instead. In LML, these are the steps below.
- *Once before finishing (LML):* call the `VerifyRepository` tool. It runs `lake exe mk_all --check`, the full `lake build` (CI builds everything; a change to a shared file such as `SpinGlasses/Basic.lean` can break chapters you never opened), `lake lint`, `check_blueprint_decls.py` (`checkdecls`), `check_blueprint_uses.py` and the book checks, with no 300-second limit. It takes about an hour and is rationed (a few runs per session, 20 minutes apart), so run it when the Lean work is done, fix what it reports, and run it once more. Report its summary, or say why it did not run.
Do not launch concurrent builds or repeat a successful suite without later edits. Long builds go through SLURM with logs on the shared file system.

- **Integration:** update callers, `public import`s needed downstream, the root module, `blueprint/lean_decls` and TeX declaration references together. Preserve names of referenced definitions in theorem names. Do not commit manually.
- **Blueprint:** The M14 chapter is `blueprint/src/chapters/spinglasses_perceptron_parisi.tex`. Chapter 7 is `blueprint/src/chapters/spinglasses_talagrand_assignment.tex` and Chapter 3 is `blueprint/src/chapters/spinglasses_talagrand_shcherbina_tirozzi.tex`; a new Talagrand chapter goes in a new file named `spinglasses_talagrand_*.tex` with an `\input` line in `blueprint/src/content.tex` (Chapter 4 is `spinglasses_talagrand_hopfield.tex`). Earlier chapters keep their files and labels. Give full hypotheses, source references and proofs that match Lean. Check environment balance and `\uses`/`\ref` targets; keep TeX ASCII and the declaration registry free of blank lines. Render if tooling is available, and report rendering separately from Lean checks.
- **Status:** update the current block and milestone checkboxes in the plan of the section you worked on with declaration names, exact hypotheses, Git revision and log paths. Update an older plan only if a shared-code change affects its results or verification. Retain historical reviews as history. Separate source implementation from completed verification, and conditional conclusions from unproved hypotheses.

## Conventions

### Tau Ceti conventions come first

LML requires Tau Ceti, and its results are meant to be contributed there. So every declaration you add or change follows Tau Ceti's rules, and the LML conventions further below apply where Tau Ceti says nothing. The sources, relative to `autoform/`, are `TauCeti/.claude/CLAUDE.md` (the rules of the repository), the `Quality pass` block of `TauCeti/.github/pull_request_template.md`, and the review rubrics `TauCetiReview/rubrics/*.md` (naming, documentation, proof quality, API design, placement, generality, reuse, correctness). Read them once per session. In short:

- **Quality pass.** Run Tau Ceti's five checks over every declaration you add or change, and put five lines in the report, each beginning `changed`, `checked`, `declined` or `n/a`, with a one-sentence note:
  - *Q1 Mathlib duplicates:* Mathlib has no declaration you add, or a more general one, under any name; a renamed Mathlib lemma or a one-line wrapper counts as a duplicate.
  - *Q2 Tau Ceti and LML duplicates:* compare by defining formula, not only by name, including `private` helpers.
  - *Q3 Hypotheses:* for each hypothesis and instance argument (`#check @foo` shows the ones from `variable` lines too), decide from the statement, not by deleting and rebuilding: *dropped* (the statement holds without it), *derived* (it follows from the others), *needed to state* (the statement does not elaborate without it) or *kept*, and a kept one needs a counterexample. Look for degenerate cases (empty type, `N = 0`) where both sides are junk values, and for classes stronger than needed (`CommRing` where `Semiring` works).
  - *Q4 Section variables:* no declaration picks up a `variable` it does not use; write `omit [...] in`.
  - *Q5 Proofs of at most 50 lines:* shorten (a Mathlib lemma, `grind`, a better induction) or split at natural stages; a reusable step becomes a public documented lemma, a proof-specific one a `private` lemma.
- **Forbidden in library code.** `sorry`, axioms other than `propext`, `Classical.choice` and `Quot.sound` (so no `native_decide`), `set_option` of any kind (heartbeats, linters, `hygiene false`), and meta code (`run_cmd`, `#eval`, elaborators, `initialize`, nonlocal macros). Measurement commands such as `#count_heartbeats` belong in scratch files only.
- **No compatibility surface.** When you rename, move or delete a declaration or module, update every use in the same change and remove the old name: no aliases, no `@[deprecated]` shims, no forwarding modules.
- **Length.** Lines of at most 100 characters, counted in characters, not bytes (`ℝ` is one character). The build's `longLine` linter reports longer lines; for a quick check, `LC_ALL=C.UTF-8 awk 'length > 100 {print FILENAME ":" FNR}' FILE` counts characters too. New files at most 1,000 lines; an existing file may grow to 1,500.
- **Projections.** Write field names, such as `e.val` and `e.property` for a subtype, not `e.1` and `e.2`. Mathlib's `numericProjection` linter allows numeric projections only on `Prod`, `Sigma`, `And` and `Iff` (and their `P` versions); LML reports the others as warnings, Tau Ceti as errors.
- **Definitions.** Every definition gets the lemma that unfolds it, `foo_def` or `foo_apply`, proved by `(rfl)`; proofs use that lemma, never `unfold`, and never `change` or `show` to hide definitional unfolding. Structures get `@[ext]`. Mark `@[simp]` only normal-form lemmas.
- **Names and notation.** A name describes the conclusion in standard terminology, and its strength matches the statement (no name that advertises a converse the statement lacks). Introduce notation sparingly and `scoped`; prefer named definitions and abbreviations to new term syntax.
- **Documentation.** A new file opens with a module docstring: a `#` title, a paragraph saying what the file proves and what it is for, a `## Main results` list (each main declaration with one line), and `## References` when there is a source. Every public definition and main theorem has a docstring, and no docstring claims more than the statement.
- **Exposure and placement.** A helper used only in one proof is `private`; a lemma that mentions only Mathlib or Tau Ceti objects is public, documented, and lives in the `ForMathlib/` file of its topic. A move updates every import and deletes the old module.

### LML conventions

- **Names and files.** Follow Mathlib style for every public declaration and private helper: `UpperCamelCase` for new modules/types/classes, `lowerCamelCase` for ordinary definitions, and statement-based `snake_case` for theorems/lemmas, retaining the spelling of referenced definitions, as in `hasDerivAt_skReplicaSmoothObjective`. Reuse the existing namespace; follow the surrounding style for fields and instances. Describe the conclusion, including signed cases or row constraints where relevant. Put book numbers in docstrings and source references, not Lean names. Use thematic files such as `Moments/Concentration.lean`, not `SKVectorTheorem1123.lean`. A file or module name must say what its content is: never `Bookkeeping`, `Helpers`, `Misc`, `Aux`, `Utils` or `Lemmas` (for example `CavityGaussianCoordinates.lean`, not `CavityIBPBookkeeping.lean`); the same holds for section headings and docstring titles. Declaration names follow the same rule: no `_aux`, `_helper`, `_new`, `_main`, `_core`, `_key`, `_final`, `_facts` or `_arith` (40 such names had to be renamed on 2026-12-14). Name a main theorem by its mathematical content, as in `not_tendsto_freeEnergy_of_moment_le`, rather than spelling out every term of a long formula (`add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log` is too long to read); fully spelled-out names suit short lemmas.
  - *How to name a theorem from a book.* Do not start from the book's label. Read the Lean conclusion and name what it says, in Mathlib order: the main object, then the relation, then the other side (`integral_log_le_log_integral_of_ae_pos`, `tendsto_freeEnergy_of_cavity_limits`); `exists_…` for an existence statement, `not_…` for a negation, `…_of_…` for the hypothesis that drives it. Name a definition by the object it is, not by the book's letter. The book number goes in the docstring ("Talagrand, Lemma 7.6.9", "the printed (7.13)") and in the blueprint `\talsource`; it never appears in the name, not even as a suffix. Renames made on 2026-12-14:

    | Name used | Content-based name |
    |---|---|
    | `lemma_7_6_9_minCoupling` | `map_exp_neg_min_coupling_and_integral_abs_sub_le` |
    | `not_tendsto_freeEnergy_printed_7_13` | `not_tendsto_freeEnergy_of_moment_le` |
    | `sk_lemma_194` | `sk_overlap_second_moments_approx_of_denominators` |
    | `IsAssignmentOperatorA`, `exists_assignment_operatorA` | `IsRowRatioLimitLaw`, `exists_isRowRatioLimitLaw` |

  - *Check before finishing:* `grep -En "^(private )?(theorem|lemma|def|abbrev) [^ ]*([0-9]+_[0-9]+|lemma_|theorem_|prop_|_aux|_helper|_new|_main|_facts|_arith)" <your files>` must print nothing. Check the `[exit status N]` line at the end of every Bash result: `grep` exits with 1 when nothing matches (here, success) and with 2 on an error; a status of 127 means the command does not exist, so the search never ran.
- **Definitions and reuse.** No one-line wrapper definitions or parallel names for the same object. Agreed exception (plan Section 18): the named objects of the smart path (type abbreviations, `smartPathField`, `smartPathEnergy`, the three derivative pieces, `smartPathBase`, `smartPathDisorder`, the potential structures, the two kernels) are definitions because each is used by many statements; a new definition needs at least three users and a reason, and a one-line body is avoided unless unavoidable. Wrappers around Mathlib or repository objects stay barred. Use direct expressions, local functions or local notation for long terms. Keep substantial objects used by several results and explain why. Search before adding a helper; inspect `have` blocks in touched proofs for existing lemmas. Instantiate those lemmas instead of copying large expressions into new equalities, while keeping intermediate facts that clarify the argument.
  Renames and signature changes are allowed if every reference is updated in the same change: callers,
  `blueprint/lean_decls`, TeX `\lean{}`/`\texttt{}` references (also the escaped `\_` spelling) and the
  plans that cite the name. For a new result about a short expression, state the lemma
  directly using that expression. For example, write `∏ i, m i (eval i '' s)`, or inside a proof bind it
  with `set … with h`. Repeated use of a short expression alone gives no reason for a new global definition.
  Use `let` only inside proofs, never in a theorem statement: every caller would have to unfold it, and
  `positivity`/`simp` can time out unfolding a local `let` (use `set … with h` and `clear_value`).
  Notation needed in two or more files is declared once as `scoped notation` in the shared file, as
  `Z[a](S, T)` in `EmbeddingSum.lean`; do not repeat a `local notation` per file (the uniform-weight law
  was declared 15 times in 11 Chapter 7 files, under two different names).
- **Every theorem you add or touch.** Ask whether concrete types (`ℝ^N`, `Fin N`, `volume`, a model Hamiltonian) can be replaced by general Mathlib objects, and whether each hypothesis can be removed or weakened. Do it when the proof allows; otherwise record in the plan what was kept and why (for example, no caller, or a numeric constant depends on it). **A more beautiful, elegant and insightful library takes precedence over an unreadable, uninsightful formalization:** prefer a short general lemma in `ForMathlib` plus a short instance over a long model-specific proof, and search the repository, Mathlib and Tau Ceti (OctoSearchLean, LeanExploreSearch, `Grep`) before writing a lemma so that nothing is duplicated.
- **Small facts with an existing lemma.** These were proved again many times: the absolute value of a sign is 1 (`abs_unit_intCast`, Mathlib); `|a * b| ≤ c * d` from `|a| ≤ c` and `|b| ≤ d` (`abs_mul_le_mul_of_abs_le`); a finite sum of terms bounded by `c` (`Finset.abs_sum_le_card_mul_of_abs_le`); an average over `n` replicas written with the law of infinitely many replicas (`Measure.integral_bind_infinitePi_comp`); the symmetry `h ↦ -h` of a centered Gaussian (`integral_comp_neg_gaussianReal`).
- **Generality and dependencies.** Generalize exactly where the proof stops using the SK Hamiltonian: arbitrary finite index types, measures or random variables when the argument permits, without unnecessary positivity or probability hypotheses. Put model-independent lemmas in the appropriate `ForMathlib/` topic and shared spin facts in `SpinGlasses/Basic.lean`. Foundational modules must not import later replica-limit modules for elementary facts. Keep one-off algebra local; migrate callers before removing duplicate proofs. Do not change unrelated modules just to broaden a lemma.
- **Mathematical hypotheses.** Prove the positivity, nonzero denominators and Bochner integrability required to interpret a logarithm, quotient or integral; Lean's total operations do not supply those facts. Check `β = 0`, `n = 1`, boundary extrema and singular laws before cancellation or an interior-extremum argument. Keep counting-measure normalization and verified matrix/pair scaling. Quantify uniform constants before `N` and any other parameter in which they are uniform.
- **No underscore-silenced hypotheses.** Never rename a binder with a leading underscore (`(_hu : Measurable u)`, `(_hprob : …)`, `fun _h => …` for an unused fact, "kept so existing callers compile") to silence the unused-variable linter. Fix the cause: delete the unused hypothesis (that is a generalization; update the callers and any blueprint text that quotes the statement), or, if it is a hypothesis of an `∃ … ∀ …` conclusion, write it as an anonymous arrow `P →`; do not introduce unused `have`s or destructuring components in tactic blocks. Idiomatic bound variables stay: `∑ _c ∈ s, x`, `⨅ (_h : p), f`, `fun _ => …`, pattern wildcards. Heed the linter message instead of hiding it.
- **Proof discipline.** No `sorry`, `admit`, extra axioms or `set_option` (see the Tau Ceti block); Lean lines are at most 100 characters. Address timeouts with mathematical lemmas, typed arguments and controlled `rw`/`calc`, rather than repeatedly elaborating large expressions. Prefer `let`/`have` to `letI`/`haveI` for propositions. Use `classical` locally only when deleting it makes the proof fail. Keep decidability arguments explicit when the statement genuinely depends on them; do not conceal them with `open Classical in` or add unused `DecidableEq` assumptions. Check the local toolchain instead of copying a dated API/deprecation list. Remove your scratch sources and `trace_state` from the checkout before finishing; retain useful proof details and logs in the report.
- **Short proofs: split long ones into lemmas.** Chapter 7 shipped proofs of 735, 604 and 468 lines (`EmpiricalConcentration.lean`), two of them near-copies for rows and columns. Such proofs are unreadable, and they are the main cause of heartbeat timeouts: every `have` enlarges the context that `simp`, `positivity`, `linarith` and unification search, and a timeout late in the proof makes Lean re-elaborate everything before it. A separate lemma is elaborated once, and using it costs only its statement. So:
  - keep proofs to at most 50 lines (Tau Ceti's Q5); when a proof passes that, or a single `have` passes about 15 lines, make each mathematical step its own lemma with only the hypotheses that step uses (private if it has no other use, in `ForMathlib` if it does not mention the model);
  - when the same argument appears twice, for example once for rows and once for columns, state it once with the varying part (the map, the index type, the constant) as a parameter and apply it twice;
  - write the proof as the book does: one short main proof that cites named steps, so a reader sees the structure from the top level;
  - plan the pieces before writing: list the steps of the paper proof, state each as a lemma, check the statements in a scratch `module` file, then fill in the proofs.
- **Fast proofs: write them fast from the start, and measure.** A declaration should use well under the default limit of 200,000 heartbeats; aim for under 50,000, and never add `set_option maxHeartbeats`. The audit of 20 December 2026 (`docs/LML_slow_proofs_audit.md`, guide in `lean-slow-proofs/`) measured every declaration of LML: 53 used more than half the limit, and three patterns explained nearly all of them. Repairing them cut the measured declarations from about 1.4 million heartbeats to 0.1 million without changing any statement.
  - *Guide:* when a proof, statement or module is slow, or stops at a heartbeat or recursion limit, first read the skill [`lean-slow-proofs/SKILL.md`](../lean-slow-proofs/SKILL.md). It gives the diagnosis order and, in `lean-slow-proofs/recipes/`, a measured repair for each pattern: a definition that uses its argument twice, an iteration combinator evaluated by a failing unification, a recursive definition unfolded at a literal, a case split followed by a search tactic, and interpreted evaluation (`native_decide`, `#eval`). The patterns below are the ones the LML audit found most often.
  - *Write these from the start:*
    - measurability and continuity of an explicit `fun`: `by fun_prop` (tag new basic lemmas `@[fun_prop]` or put them in context with `have`), not a term `(hf.comp hg).mul …`. A term-mode `h.comp h'`, `.prodMk`, `Measurable.comp`, `sum_le_sum fun …` or `Fintype.sum_… (a := …)` checked against a goal written as an explicit `fun` or big operator makes Lean unify the goal while the functions are still unknown, and it unfolds definitions to solve that; measured costs were 100 to 1,000 times too high (190,609 heartbeats for an 8-line measurability lemma that `fun_prop` proves in 370);
    - if a term is needed, elaborate it first and then compare: `have h := (hf.comp hg).prodMk …` followed by `exact h` (add the comment `-- elaborated before it is unified with the goal, which is much cheaper`), or name the *inner* map, `(f := fun p => (p.1, p.2 i))`, or give the implicit types, `(α := …) (β := …)`. Do not name the *outer* function or the summands of `sum_le_sum`: that made two proofs exceed the limit;
    - for a `sum_le_sum`/`prod_le_prod` step, defer the pointwise term: `sum_le_sum fun i _ => by exact …`;
    - `linarith` with the product as a hint (`linarith [mul_le_mul_of_nonneg_left h hx]`) before `nlinarith`. `nlinarith` multiplies pairs of every hypothesis in context, so in a long proof each call costs 15,000 to 30,000 heartbeats; in the audit, 112 of the 255 `nlinarith` calls in the heaviest proofs (44%) were closed by `linarith` with the same hints. Put a genuinely nonlinear inequality in its own lemma with only its hypotheses;
    - in a long proof with large hypotheses, every `linarith`/`nlinarith`/`positivity` call pays for the whole local context: twenty small calls cost as much as one hard one. Use `linarith only [facts]` or a direct term (`mul_le_mul_of_nonneg_left h hc`, `le_self_pow₀`, `div_nonneg`), and `clear` large hypotheses before `simp_all`/`fin_cases`; a `congr 1` on large sums becomes `refine congrArg f ?_`.
    - no `fin_cases i <;> fin_cases j <;> … <;> simp_all` or `interval_cases … <;> nlinarith` in a large context: the search runs once per case on every hypothesis (27 cases of `simp_all` cost 152,000 heartbeats for a fact about `Fin 2`). Use one argument without the split (a cardinality, `Finset.card_erase_of_mem`, a bound), or `simp at h ⊢` with the hypotheses it needs;
    - keep `Nat.iterate`, recursive definitions and `decide` away from large literals: unfold one step at a generic index (`simp only [f]` in an induction step), state closed forms by induction.
  - *Measure.* Put `#count_heartbeats in` before the declaration (needs `import Mathlib.Util.CountHeartbeats`; in a `module` file a plain `import` line after the others works). It turns asynchronous elaboration off, so it counts the proof body, and it removes the limit, so run measurement files under `timeout 600`. Counts are deterministic: judge a change by the count, not by wall time. `lake env lean --json File.lean` gives the messages with positions.
  - *Localize before repairing.* The name of the slow step is not the cause (an `interval_cases` that looked guilty cost nothing; the cost was a `.comp` three lines above). Copy the file to a scratch directory, truncate it after the declaration, and append variants of the declaration under new names, each under `#count_heartbeats in`: one step replaced by `sorry`, then candidate repairs. Keep the repair with the lowest count that compiles, and recount after applying it.
  - *Tools:* [`agent/tools/slow_proofs/`](../agent/tools/slow_proofs/README.md), run as `python3 agent/tools/slow_proofs COMMAND` from `autoform/` (README there). `rank FILE…` counts every declaration of some files; `profile FILE NAME` cuts a long tactic proof after successive top-level tactics to show which stretch is expensive; `rewrite FILE NAME` tries the mechanical repairs (`have h := …; exact h` for each term-mode `have`/`exact`/whole proof, `by fun_prop`); `linarith FILE NAME` replaces `nlinarith` by `linarith` wherever the proof still compiles; `variants SPEC.json` measures hand-written variants. `rewrite` and `linarith` write into the source only with `--apply`. The full ranking of 20 December is `docs/LML_slow_proofs_audit/heartbeats_2026-12-20.tsv`.
  - *Before finishing a file,* count its declarations once with `python3 agent/tools/slow_proofs rank FILE`. Anything above 50,000 is a defect to repair in the same session, not later.
- **Computations as `calc`, not `have` + `rw` chains.** A sequence like `have h1 := …; have h2 := …; rw [h1, h2] at h3; linarith` hides what is being proved; the reader has to replay every rewrite. Write the computation as a `calc` block whose lines display each intermediate expression, each justified by one lemma or one short tactic:
  ```lean
  -- avoid
  have h := log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne'] at h
  linarith
  -- prefer
  calc log x = log (x / p) + log p := by rw [log_div hx.ne' hp.ne']; ring
    _ ≤ (x / p - 1) + log p := by gcongr; exact log_le_sub_one_of_pos (div_pos hx hp)
  ```
  Each `calc` step elaborates against a small explicit goal, which also avoids timeouts. Keep a `have` for a fact that is used several times, and name it by what it says (`hZ_pos`, not `h3`).
- **Docstrings state results, not the search for them.** A docstring says what the declaration states and where it comes from in the source (equation number, line). No draft reasoning, exclamations or corrections in passing ("Wait —", "!", "in fact α/96"): these were found in committed Chapter 7 docstrings. Every declaration named in a module docstring must exist; check with `Grep` after renames.
- **Comparison with Talagrand (hypothesis audit).** For every theorem that formalizes a displayed formula, lemma or exercise of the book, open the book passage next to the Lean statement and answer four questions in the report and in a blueprint remark. Quote the book's own hypotheses (for Chapter 6 these are the rate bound `γ ≤ γ₀`, Property `C(N, γ₀, B, B*)` for every `N`, the Poisson clause counts of (6.4) or their per-clause form of Exercise 6.2.3, and the appendix facts as cited; for Chapter 5 see section 16 of its plan; for Chapter 7, the conditions of Theorem 7.4.1, `β ≤ β(α)`, `M = ⌊N(1+α)⌋` and `βN ≥ 1`, which the book assumes for the rest of the chapter, and the per-result list in section 6 of its plan).
  1. *Is each Lean hypothesis assumed by the book?* A Lean hypothesis the book does not assume is allowed only if the proof needs it and the book leaves the step implicit (for example integrability, a lower bound on a normalizer, measurability); say which. Examples of what is not allowed: assuming a number, bound or identity that the book proves as a conclusion in the same passage (such as the constant variance of `S_{k,t}`, positivity of the partition function, or the factorization in Lemma 2.2.2), or taking as a premise a symmetry the book derives ("all `k` contribute equally" is proved from the invariance of the law, e.g. `Pold` invariant under swapping a row with the last, or avoided by stating the sum over `k` first), or asking for measurability or boundedness of a function on a finite set (a spin-only `f` on `Σ_N^n` is measurable and bounded for free: state the theorem for it without those hypotheses, or add a corollary that derives them).
  2. *Is each Lean hypothesis needed, and can it be weakened cheaply?* Delete it, weaken it, or replace a numerical bound by the integrability that the proof actually uses (for example a Stein or integration-by-parts lemma should assume `Integrable (z * F z)` and `Integrable F'`, and the bounds `u ≤ B`, `|u'| ≤ D`, `|u''| ≤ D₂` should appear only in a corollary). Keep the book's stronger assumption when weakening needs new estimates (say so in one line) and never weaken to something the book's later steps cannot use.
  3. *Does the Lean statement shorten the book's argument, prove a stronger statement, or supply an omitted argument?* Cite the passage and say why the step belongs there.
  4. *Is every difference recorded?* Changed hypotheses, conclusions, normalization (`N` versus `N + 1` spins), ranges of parameters (open versus closed interval, `r = 0`), and any theorem that is a precursor of the printed formula rather than the formula itself (do not label it with the book's equation number; for instance a sum over `k` before the symmetry that turns it into `α√N` times the last constraint) go into a blueprint remark. Distinguish fixed-system statements, estimates uniform in size, large integer replica counts and real parameters near zero. Explain exclusions by the extra mathematical claim and agreed scope, rather than calling them "motivation" or an "assignment". General helper assumptions and explicitly conditional theorems are allowed; neither may be presented as an unconditional source theorem.
- **Evidence and communication.** Reports start with “Written for: ...” and use plain language and they/them for unknown pronouns. Record the Git revision, log paths, exact hypotheses, the quality-pass lines Q1–Q5 for the declarations you added or changed, and what remains open. Distinguish source inspection, scratch proofs, current-module compilation, full-tree checks and blueprint rendering. Axiom checks must show only `propext`, `Classical.choice`, `Quot.sound`. Never infer completion from a commit title or from an unrun check.
- **Shared work and handoff.** Preserve concurrent and uncommitted work outside the task. Do not commit; the user's tooling does that. Keep one current status per milestone, link older audits as history, and update the plan and runner instructions as work is implemented. Remove completed tasks from the action list and record useful reused lemmas, tested ideas and advice for the next runner.
- **Findings about the book.** Every misprint, skipped step, implicit or wrong hypothesis, counterexample or rate difference you find must be written as a labelled remark in the blueprint (plain language, source line link, printed versus correct statement, reason, Lean names) and added to the chapter's 'Errata and differences from the book' section (`sec:sg-tal:sk-errata` for Chapter 1, `sec:sg-tal:vstat-errata` for Chapter 5, `sec:sg-tal:diluted-errata` for Chapter 6, `sec:sg-tal:assign-errata` for Chapter 7, `sec:pp:errata` for the perceptron paper; keep those sections last in their chapter file).
- **Papercuts.** Add any tooling problems or traps you hit to `docs/papercuts.md`.
