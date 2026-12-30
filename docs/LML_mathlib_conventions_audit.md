# LML Mathlib conventions audit and improvement plan

**Audit date:** December 30, 2026  
**LML revision:** `ac7f7949c`  
**Lean:** `v4.38.0-rc2`  
**Mathlib:** `3b556f815`  
**Tau Ceti:** `main-2026-12-29` (`b6b2d08d6`)

Sections 1 to 5 are the audit of this revision. Links to line numbers refer to it, so they can be out of date. Section 6 records what has been done since then.

## 1. Overall assessment

LML already conforms well to many Mathlib conventions. Its main opportunities for improvement concern API reuse, mathematical generality, declaration placement, and proof readability.

The standards used for this audit are the 792 Mathlib conventions (`mathlib-conventions/conventions.md`) and the distilled 52-rule checklist (`mathlib-conventions/distilled-conventions.md`). Both files are in the surrounding `autoform` repository, not in LML.

| Area | Assessment |
|---|---|
| Module documentation | Excellent |
| Linter configuration | Strong |
| Tactic discipline | Strong |
| Simplification discipline | Strong |
| Naming | Good, with some inconsistencies |
| Proof readability | Mixed |
| Mathematical generality | Good, with remaining opportunities |
| Existing API reuse | Improving substantially |
| File organization | Good, with some misplaced foundations |
| Public API design | Needs further consolidation |
| Proof performance | Promising, requires measurement |

The audit used a repository-wide source scan, targeted declaration reviews, recent commit inspection, and seven Octo semantic searches scoped to `repo:anhhuyalex/LML`.

## 2. Quantitative findings

I compared LML with its locally pinned Mathlib revision, `3b556f815`.

| Metric | LML | Mathlib |
|---|---:|---:|
| Lean modules | 3,535 | 8,801 |
| Source lines | 835,350 | 2,394,843 |
| Recognized theorem and lemma declarations | 28,525 | 194,243 |
| Module documentation coverage | 99.94% | 98.47% |
| Files exceeding 1,000 lines | 15 | 258 |
| `erw` occurrences | 6 | 485 |
| `simp_all` occurrences | 63 | 2,168 |
| `simp ... at *` occurrences | 11 | 294 |
| `convert` occurrences | 452 | 4,581 |
| `simp only` occurrences | 15,329 | 27,559 |
| `rw [show ...]` occurrences | 897 | 539 |
| Consecutive `rw` sequences | 1,514 | 2,020 |
| `have` occurrences | 82,803 | 43,673 |

These counts come from a source-level scan with comments and strings excluded. Declaration and tactic counts are approximations. Differences in the mathematical subject matter also affect proof structure.

Every tracked LML library module appears in the root import file. The two modules without module documentation are import-only tactic entrypoints.

I verified that the current Lake configuration enables Mathlib's standard linter set. A fresh full build and lint run remains pending for the audited revision.

## 3. Detailed findings

### 3.1. Proof style and readability

Relevant conventions include #1, #2, #5 and #175.

LML makes substantially more use of intermediate `have` statements than Mathlib. Many are appropriate because LML formalizes long mathematical arguments. Others introduce unnecessary intermediate names.

For example, [PosSemidef.lean](../LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/PosSemidef.lean#L193) contains:

```lean
have h := (hA N).submatrix (fun l : Fin k => (⟨f l, hlt l⟩ : Fin N))
exact h
```

The same argument can be expressed directly:

```lean
exact (hA N).submatrix (fun l : Fin k => (⟨f l, hlt l⟩ : Fin N))
```

A more consequential pattern occurs in [SymmetrizedGaussianMatrix.lean](../LeanMachineLearning/ForMathlib/Probability/RandomMatrix/SymmetrizedGaussianMatrix.lean#L62):

```lean
by_cases h1 : i = k <;> by_cases h2 : j = l <;>
  by_cases h3 : i = l <;> by_cases h4 : j = k <;>
  simp_all <;> norm_num <;> grind
```

The underlying argument concerns the inner product of vectors supported on two coordinates. A reusable lemma about those vectors could simplify this proof and improve related Gaussian matrix arguments.

The 897 inline `rw [show ...]` occurrences also warrant review. Substantial intermediate equalities should become named facts or steps in a `calc` block.

**Assessment:** Good use of structured proofs, with opportunities to eliminate unnecessary intermediate statements and extract recurring mathematical arguments.

### 3.2. Simplification and tactic usage

LML performs particularly well here.

The repository has:

- No detected committed proof-search tactics such as `exact?` or `simp?`.
- No detected legacy `induction'`, `cases'` or `refine'` tactics.
- No detected heartbeat or recursion-depth overrides.
- Extensive use of `simp only`, `positivity`, `gcongr` and `fun_prop`.
- Only six uses of `erw`.

The remaining `erw` occurrences are suitable for individual review. For example, [GaussianProduct.lean](../LeanMachineLearning/ForMathlib/Probability/RandomMatrix/GaussianProduct.lean#L358) uses `erw` with `integral_map`. An explicit identification of the measure and integrand may permit ordinary rewriting.

The audit also identified 91 occurrences of `convert` without an explicit `using` depth on the same line. These require inspection before classification.

**Assessment:** Strong. Target individual problematic proofs while preserving Mathlib's preference for ordinary terminal `simp`.

### 3.3. Reuse of existing Mathlib declarations

This is one of the highest-priority opportunities.

A particularly clear example is [ReplicaProduct.lean](../LeanMachineLearning/ForMathlib/Probability/Gibbs/ReplicaProduct.lean#L44).

```lean
theorem exists_abs_le_of_finite {X G : Type*}
    [Finite X] [Lattice G] [AddGroup G] (f : X → G) :
    ∃ C : G, ∀ x : X, |f x| ≤ C :=
  Finite.exists_le fun x => |f x|
```

This declaration is an immediate specialization of Mathlib's `Finite.exists_le`. Its identifier appears in 82 matching source lines across 42 LML files.

Callers can instead use:

```lean
obtain ⟨C, hC⟩ := Finite.exists_le fun x => |f x|
```

That removes a dependency on an unrelated Gibbs API for a basic order-theoretic result.

The same file contains a family of uniformly bounded function lemmas, including `exists_abs_le_const`, `exists_abs_le_sum`, `exists_abs_le_add` and `exists_abs_le_mul`. The family should be reviewed together against Mathlib's boundedness APIs.

**Assessment:** Existing reuse is extensive, but highly connected redundant declarations deserve priority because removing them benefits many downstream proofs.

### 3.4. Generalization of mathematical statements

Recent LML work shows substantial progress.

- Commit `219c449dd` removes countable-generation and completeness assumptions from a Stieltjes continuity theorem.
- Commit `9ab96c444` generalizes spectral convergence to arbitrary filters.
- `Weights.norm_normalized_weighted_sum_le` works for arbitrary finite index types and real seminormed spaces.
- The first-moment witness theorem in [LintegralAverage.lean](../LeanMachineLearning/ForMathlib/MeasureTheory/Integral/LintegralAverage.lean#L30) requires no unnecessary measurability assumption.

A remaining example occurs in [IIDAverage.lean](../LeanMachineLearning/Optimization/NTK/Foundations/IIDAverage.lean#L36).

`ae_tendsto_matrix_of_forall_entry` currently specializes to real matrices, finite index types, sequences indexed by natural numbers, and the filter `atTop`.

The underlying proof combines two existing results:

- `MeasureTheory.ae_all_iff`
- `tendsto_pi_nhds`

A natural general theorem would support countable index types, arbitrary topological codomains, arbitrary filters and potentially sample-dependent limits.

The existing matrix result could then follow from the general theorem.

**Assessment:** Good direction. Extend this review to private helpers as well as public mathematical results.

### 3.5. API design and Tau Ceti reuse

The latest commit, `ac7f7949c`, provides several good examples.

In particular, [IIDAverage.lean](../LeanMachineLearning/Optimization/NTK/Foundations/IIDAverage.lean#L50) now uses Tau Ceti's `meas_ge_le_variance_div_card_mul_sq_pi` and removes a locally proved Chebyshev theorem.

Similarly, [PiMixture.lean](../LeanMachineLearning/ForMathlib/MeasureTheory/Measure/PiMixture.lean#L67) uses the shared integral formula for combinations of measures.

Currently, 1,145 LML modules directly import Tau Ceti.

There remain specialized integration lemmas such as `integral_sum_sub_mul_sum_add_mul` in [ReplicaProduct.lean](../LeanMachineLearning/ForMathlib/Probability/Gibbs/ReplicaProduct.lean#L991). It has two current call sites and expresses a specific linear combination of integrals.

The preferred approach is to assess whether these callers can use Mathlib's `integral_finsetSum`, `integral_sub` and `integral_add` directly. If a common abstraction is useful, it should support arbitrary real normed-space-valued observables.

**Assessment:** Strong recent improvement. Continue consolidating APIs as Tau Ceti adds more reusable results.

### 3.6. Naming conventions

Most recent LML theorem names follow Mathlib's statement-driven style. Names such as `tendsto_integral_norm_integral_sub_of_inv_add` describe the actual mathematical conclusion.

Some older declarations retain names that are less discoverable.

| Current declaration | Suggested direction |
|---|---|
| `folkloreBound` | `exists_twoHiddenLayer_integral_abs_sub_le` |
| `univariateSamplingBound` | Name expressing the existence of threshold approximants and the squared error bound |
| `depthSeparation` | Name expressing the lower bound on approximation error |
| `exists_abs_le_of_finite` | Direct use of `Finite.exists_le` |

Historical theorem names and references should appear in docstrings.

Renamings require coordinated updates to Lean callers, module documentation and the blueprint. Public compatibility aliases should be provided where appropriate.

### 3.7. Code formatting

The largest mechanical inconsistency is lambda notation.

LML heavily favors `fun x =>`, whereas the supplied conventions recommend `fun x ↦`. For the literal binder `x` alone, the source scan found 8,049 matching lines using `=>` and 909 using `↦`.

There are also:

- 41 occurrences of `Type _` or `Sort _`.
- 337 occurrences of `by exact`.
- 17 occurrences of `by rfl`.
- 109 `noncomputable section` declarations.

These should be reviewed in context. For example, an entire section of real-valued integration definitions may reasonably be noncomputable.

Mathlib's current `lambdaSyntax` linter checks legacy `λ` syntax. It does not enforce the preferred `↦` spelling.

**Assessment:** Mainly minor formatting improvements, best introduced incrementally.

### 3.8. Documentation

This is one of LML's strongest areas.

All substantive audited modules contain module documentation. Many also identify their mathematical sources, explain the results and list the principal declarations.

The remaining work is largely semantic:

- Verify that docstrings agree exactly with their Lean statements.
- Update lists of main results after deleting duplicates.
- Use standard mathematical terminology consistently.
- Explain non-obvious assumptions and mathematical limitations.
- Keep proof details in ordinary comments or module documentation.

The rate of documentation coverage is already excellent. Improving accuracy offers greater value than increasing comment volume.

### 3.9. File organization and dependency direction

The highest-frequency convention in the catalog, #719, concerns canonical placement of declarations.

LML's `ForMathlib` structure generally reflects Mathlib well. However, five `ForMathlib` modules contain a total of ten direct imports from `Optimization/Renormalization`.

The imported files include:

- [FinpartitionPairing.lean](../LeanMachineLearning/Optimization/Renormalization/FinpartitionPairing.lean)
- [PairingCardinality.lean](../LeanMachineLearning/Optimization/Renormalization/PairingCardinality.lean)
- [Gaussian.lean](../LeanMachineLearning/Optimization/Renormalization/Gaussian.lean)

Pair partitions, their cardinalities and Wick's formula are general mathematical foundations. Their natural homes are the corresponding partition, combinatorics and Gaussian probability modules under `ForMathlib`, or Tau Ceti when an appropriate API exists there.

This would improve dependency direction and make these results easier to reuse outside renormalization.

There are also 15 files exceeding 1,000 lines. The most important candidates for a division along mathematical boundaries include:

- `ReplicaProduct.lean`
- `SubExponential.lean`
- `Cumulant.lean`
- `EnergyLimit.lean`

File size alone should not determine the split.

### 3.10. Typeclasses, instances and performance

Recent removal of unused typeclasses is encouraging. The remaining review should concentrate on typeclasses that may restrict the applicability of otherwise general mathematical results.

For performance, use the existing slow-proof audit (`docs/LML_slow_proofs_audit.md` in the `autoform` repository). Re-measure affected declarations at the current revision before drawing conclusions about elaboration cost.

The source scan also identified eight `sorry` occurrences across five Optimization files. These represent mathematical completeness obligations and should be tracked separately from coding-style findings.

## 4. Implementation plan

### Phase 1 — Establish a reproducible audit baseline

- Save the detailed report in `docs/LML_mathlib_conventions_audit.md`.
- Record the LML, Lean, Mathlib and Tau Ceti revisions.
- Add a reproducible source-audit script reporting measurable convention patterns by library area.
- Run the full build and lint checks on the cluster.
- Establish baseline counts so future improvements can be measured.

### Phase 2 — Remove high-impact redundancy

| Priority | Work item |
|---|---|
| P0 | Replace uses of `exists_abs_le_of_finite` with Mathlib's `Finite.exists_le`. |
| P0 | Review the bounded-function API in `ReplicaProduct.lean`. |
| P0 | Replace remaining provable specializations of Tau Ceti and Mathlib results. |
| P1 | Consolidate specialized integral linearity lemmas. |
| P1 | Generalize entrywise convergence results currently in NTK. |
| P1 | Review repeated weighted-average and finite-product arguments. |

For every candidate, search Octo, Mathlib, Tau Ceti and the current LML checkout. Octo served revision `994cb833` during this audit, so local verification is essential. It returned some declarations that recent commits have already removed.

### Phase 3 — Improve mathematical generality and placement

Start with `ForMathlib`, followed by SpinGlasses and Optimization.

For each declaration, review:

- Whether the scalar type must be `ℝ`.
- Whether `Fin N` can become an arbitrary finite or countable type.
- Whether a sequence can become an arbitrary filter.
- Whether the measure must be `volume` or a probability measure.
- Whether hypotheses or typeclasses can be weakened.
- Whether one general theorem can support several specializations.

Move pairing and Wick calculus foundations into their canonical dependency-light modules. Preserve existing imports through compatibility modules where appropriate.

Document the reason whenever a concrete type or stronger hypothesis is mathematically necessary.

### Phase 4 — Improve proofs, naming and formatting

- Review the six `erw` occurrences.
- Inspect unnecessary `have` statements and dense rewriting chains.
- Review broad simplification in long or expensive proofs.
- Rename unclear public declarations with corresponding blueprint updates.
- Apply `↦`, `Type*`, term-style proofs and other mechanical conventions to affected modules as they undergo substantive review.

Group changes into small, mathematically coherent commits. Coordinate changes to upstream-owned files with their maintainers.

### Phase 5 — Prevent recurring problems

Update the autoformalization instructions with a mandatory review pass for newly written declarations.

Every new theorem or substantial helper should be checked for:

1. Existing Mathlib, Tau Ceti or LML equivalents.
2. Natural generality and minimal hypotheses.
3. Correct namespace and file placement.
4. Mathlib-style naming.
5. Necessary public documentation.
6. Clear and economical proof structure.
7. Correct downstream use.

Use the full conventions catalog as a review reference and the distilled checklist for routine development. Automated checks should flag measurable patterns, with mathematical review handling semantic decisions.

## 5. Acceptance criteria

Each refactoring batch should pass the applicable repository checks:

```bash
lake exe mk_all --check
lake build LeanMachineLearning
lake lint
lake exe checkdecls blueprint/lean_decls
python3 scripts/check_blueprint_decls.py
python3 scripts/check_blueprint_uses.py
```

Additionally:

- Rebuild every affected downstream caller.
- Check axioms for changed mathematical theorems.
- Verify that generalized statements preserve the intended source results.
- Measure heartbeat changes for performance-sensitive proofs.
- Update the audit report with completed work and remaining findings.

The audit supports prioritizing **API reuse, generalization and canonical placement**. Mechanical formatting can follow as modules are reviewed. This approach should make LML substantially easier to maintain and prepare more of its mathematical foundations for contribution to Tau Ceti.

## 6. Progress

### 6.1. Counting script

`python3 scripts/audit_mathlib_conventions.py` prints the counts of Section 2 for each library area. It removes comments and strings first. On the audited revision it reproduces the numbers of files, lines, `have`, `simp only`, `simp_all`, `simp at *`, `convert`, `erw`, `by exact`, `by rfl`, `Type _` and noncomputable sections of Section 2 exactly. It counts 28,527 theorems and lemmas (the audit has 28,525) and 901 `rw [show ...]` (the audit has 897). Its numbers for consecutive `rw` are lower, because it counts only one-line `rw` steps with the same indentation. The option `--list PATTERN` prints the places, and `--root .lake/packages/mathlib/Mathlib --total` gives the numbers for Mathlib.

Counts by area at the audited revision, for the patterns that a review can change:

| Pattern | total | ForMathlib | SpinGlasses | Optimization | other |
|---|---:|---:|---:|---:|---:|
| files over 1,000 lines | 15 | 7 | 2 | 6 | 0 |
| `sorry` | 8 | 0 | 0 | 8 | 0 |
| `erw` | 6 | 4 | 1 | 1 | 0 |
| `simp_all` | 63 | 47 | 8 | 3 | 5 |
| `simp at *` | 11 | 4 | 6 | 0 | 1 |
| `convert` without `using` | 91 | 61 | 17 | 11 | 2 |
| `rw [show ...]` | 901 | 560 | 231 | 107 | 3 |
| `have h := ...` followed by `exact h` | 104 | 46 | 39 | 18 | 1 |
| `by exact` | 337 | 184 | 59 | 94 | 0 |
| `Type _` or `Sort _` | 41 | 26 | 11 | 3 | 1 |

### 6.2. Completed

- **`Finite.exists_le` (3.3).** `exists_abs_le_of_finite` and `exists_abs_le_const` are deleted, and the 42 files that used the first one call Mathlib's lemma. Mathlib has no lemmas that combine statements of the form `∃ B, ∀ x, |f x| ≤ B`; its boundedness lemmas are about sets and bornologies. So the closure lemmas for sums, differences and products stay. They moved from the file on replica Gibbs measures to `ForMathlib/Algebra/Order/Ring/UniformlyBounded.lean`, and the one for products needs only `IsOrderedRing`.
- **Integral of a linear combination (3.5).** `integral_sum_sub_mul_sum_add_mul` is private, with a shorter proof from `integral_add`, `integral_sub` and `integral_finsetSum`. It stays real-valued, because both callers evaluate the real-valued pair combination `replicaPairCombination`.
- **Entrywise convergence (3.4).** `MeasureTheory.ae_tendsto_pi_iff` states the equivalence for a countable product of arbitrary topological spaces, any filter, and a limit that can depend on the sample. The matrix lemma of the NTK folder is deleted; its three callers use the general lemma for rows and columns.
- **`erw` (3.2).** Five of the six uses are replaced. The last one is in `GaussianProduct.lean`, which another contributor maintains.
- **Partitions, cumulants and Wick's formula (3.9).** Twelve files moved from `Optimization/Renormalization` to `ForMathlib/Order/Partition`, `ForMathlib/Probability/Moments` and `ForMathlib/Probability/Distributions/Gaussian/Moments`. No `ForMathlib` module imports from `Optimization`, `SpinGlasses`, `SequentialLearning` or `Online` any more. The declarations are now in the namespaces `Finpartition`, `OrderedFinpartition` and `ProbabilityTheory`. The file on cumulants had 1,345 lines; its three algebraic parts are separate files. The Wick sum is defined for a kernel with values in any field, and its recursion needs only `2 ≠ 0`. There are no compatibility modules, because the conventions of Tau Ceti ask to remove old names and forwarding modules, and all callers are in this repository.
- **Names (3.6).** The table lists the new names. The docstrings and the blueprint keep the historical names.

| Old name | New name |
|---|---|
| `folkloreBound` | `exists_twoHiddenLayer_integral_abs_sub_le` |
| `univariateSamplingBound` | `exists_threshold_integral_sub_sq_le` |
| `barronSamplingBound` | `exists_threshold_integral_sub_sq_le_of_mem_barronClass` |
| `depthSeparation` | `one_eighth_le_integral_abs_deltaTentIter_sub_eval` |
| `sobolevBallApprox` | `exists_mlp_abs_eval_sub_le_of_mem_sobolevBall` |
| `sobolevBallApprox_optimalSize` | `exists_mlp_optimalSize_of_mem_sobolevBall` |
| `gaussianConstant` | `sqrt_two_pi_pow_div_det_eq` |
| `orthogonalDecomposition` | `eq_mul_add_mul_one_sub` |

- **One-use facts (3.1).** All 94 places with `have h := t` directly followed by `exact h`, or with one tactic line between the two, were examined outside the two folders named in 6.4. Five of them now give the term directly. The others stay on purpose. Either the tactic line changes the fact, or the direct term is worse: for compositions such as `hf.comp hg`, Lean must then find the functions by unification with the goal, and several proofs exceed the heartbeat limit. So this pattern is not a finding by itself; replace it only when the file still compiles at about the same cost.
- **Rewrite chains.** Twelve chains with five or more steps are split.

### 6.3. Reviewed and kept

- *Weighted averages and finite products (Phase 2, P1).* Semantic searches show that the shared lemmas exist already, in general form: `Weights.norm_normalized_weighted_sum_le`, `Weights.abs_sum_mul_le`, `MeasureTheory.norm_inv_integral_smul_integral_smul_le`, `norm_tsum_prod_pi_smul_le` and `Finset.norm_prod_sub_prod_le_sum_prod_erase_mul`. No new consolidation was needed.
- *Broad `simp` and `convert` in `ForMathlib`.* All 52 uses of `simp_all` or `simp only [...] at *` and all 61 uses of `convert` without `using` were read. The `simp_all` calls close small case distinctions, as in Mathlib. The four calls `simp only [...] at *` that did not close a goal are now restricted to the facts they change. The `convert` calls compare instances or reducible forms and stay.
- *Private lemmas with the same name.* Of the 27 names that occur in more than one file, only `inv_sq_mul_sq_le` was the same statement twice; it is now the shared lemma `ProbabilityTheory.inv_sq_mul_sq_le_half_add_rpow_neg_four`.
- *Scalar types.* The monomial inequality and the Lipschitz bound for polynomials on a cube hold in every seminormed commutative ring (`Finset.norm_prod_pow_sub_prod_pow_le`, `MvPolynomial.exists_norm_eval_sub_eval_le`).
- *`Finpartition.Pairing`.* Tau Ceti has the predicate `Finpartition.IsPairing` but no pairing sums or counts. The LML type is the subtype of this predicate, so nothing is duplicated.

### 6.4. Remaining

- One-use facts in the folders `SpinGlasses/Panchenko` and `SpinGlasses/Perceptron/ParisiFormula`, and the matrix entry computation of `SymmetrizedGaussianMatrix.lean` (another session works on these). About 100 uses of `rw [show ...]` in the two folders were read: most are short `ring` or `omega` rewrites, which Mathlib also uses, and only the repeated pattern `x ^ 4 = (x ^ 2) ^ 2` is to be replaced.
- `EnergyLimit.lean`, `ReplicaProduct.lean` and `SubExponential.lean` have more than 1,000 lines.
- `↦` and `Type*`: change them in files that are edited for another reason.
- The eight `sorry` in five files of `Optimization` are mathematical tasks.
- The heartbeats of the slowest proofs have not been measured again at the current revision.
