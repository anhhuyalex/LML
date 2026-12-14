# Krzakala--Zdeborová chapter: plan and to-do list

Blueprint: [inference_zdeborova.tex](../blueprint/src/chapters/inference_zdeborova.tex).
Base revision for this round: `9e143a09` (part of the work is in `01c458b5`).
Duplicate searches: Octo (`repo:anhhuyalex/LML` and `mathlib`) and `rg` over `LeanMachineLearning`.
Octo indexes only what is on GitHub, so always run `rg` too.

## To do

### CI: the Talagrand book build overflows the Lean stack

- [ ] `scripts/build_talagrand_book.sh home_page/talagrand` fails on push with
  `Stack overflow detected. Aborting.` while evaluating 5208 `#check` commands in
  `book/typstverso/ExportLean.lean`. Reproduce locally, find the cause, fix it. The same builder
  makes the Zdeborova book, so it is checked too.

## Done

- Section 1.3: log-likelihood lemmas, Theorem 4 and Lemmas 3 and 4, the variational formula, the
  mean-field bounds, the Curie--Weiss ansatz with the corrected (1.17), blueprint section, errata.
  All new theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Duplicates removed: the two Jensen reruns now use `ProbabilityTheory.mul_integral_le_cgf`; the
  one-spin Gibbs principle in `BinaryEntropyTanh.lean` now comes from Theorem 4; the exponential
  bounds are `MeasureTheory.integral_exp_mem_Icc_of_ae_abs_le`; one `have hexp` became a lemma.
- Audit of Gärtner--Ellis, Laplace, Varadhan, Legendre and Curie--Weiss statements against the
  notes. Removed redundant hypotheses: the general Laplace forms no longer assume the maximum,
  continuity at `x₀` or `x₀` in the support; `convex_envelope_real_spec` no longer assumes a lower
  bound (it follows from boundedness at slope `0`).
- `lake build` was broken at `d1bd7ce1` in `Assignment/EmpiricalConcentration.lean` (wrong argument
  name and two unfinished goals). Repaired; no statement changed.

## Kept as is, and why

- `tendsto_inv_mul_log_sum_exp_sq_add` keeps its grid-point proof. The mean-field bound would give a
  second lower bound, but `tendsto_inv_mul_log_of_le_of_le_sqrt_mul` would lose its only caller, and
  the per-fibre Stirling bound is still needed for the large deviation statements.
- The Curie--Weiss uniqueness lemmas keep `0 ≤ β`: the notes assume it, and dropping it needs a new
  version of `tanh_mul_add_eq_of_isMaxOn`.
- The real-line Gärtner--Ellis lower bounds keep probability laws, as in the notes. The dual-space
  versions already cover finite nonzero measures.
- The extended-real Gärtner--Ellis theorem assumes convexity and lower semicontinuity of the
  cumulant; it goes beyond the notes and the blueprint says so.
