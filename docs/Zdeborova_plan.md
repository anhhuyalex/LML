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

### Section 1.4 (the cavity method) -- after Section 1.3

- [ ] Search before writing: the one-added-spin identity, the dual formula (1.23), concentration
  implying convergence of expectations, the Cesàro step.
- [ ] (1.18) and the exact one-added-spin identities: `⟨S₀⟩` for `N + 1` spins, and `Z_{N+1}/Z_N`
  with all finite-size factors (the notes' (1.21) drops them).
- [ ] Under a unique maximizer: `⟨S₀⟩ → tanh (β (m* + h))`, the ratio limit, and (1.22).
- [ ] (1.19) and the Cesàro step, with the existence of the ratio limit as a hypothesis.
- [ ] (1.23): `max φ̃ = max φ` for `β ≥ 0`, equal values at fixed points.
- [ ] Blueprint section and errata remarks (index in (1.19), direction of the Cesàro step,
  (1.21) is a limit and not an identity, `β ≥ 0` in (1.23)).

### Duplicates and generalizations found while searching for Section 1.4
- [ ] The Curie--Weiss weight `β/(2N) (∑ σ)² + h ∑ σ` is written out in full in most files of
  `Hopfield/CurieWeiss/` (31 matching lines in `Concentration`, 23 in `LargeDeviations`, 12 in
  `Magnetization`). Name the energy once, restate `cwBoltzmann` with it, and migrate callers
  without changing public statements.
- [ ] Gibbs averages there are written both as ratios of sums and as integrals against
  `Measure.count.tilted`. Move the internal proofs to the measure form
  (`integral_count_tilted`, `real_count_tilted_finset`).
- [ ] `tendsto_gibbs_mean_magnetization` is the case `G = id` of
  `tendsto_integral_comp_magnetization`. Extend the latter to arbitrary finite index types, then
  derive the former (and `tendsto_gibbs_mass_ball_of_unique_maximizer`) from it.
- [ ] `SpinGlasses.units_cast_sq` (`Basic.lean`) and `Int.cast_units_mul_self`
  (`ForMathlib/Data/Int/Order/Units.lean`) state the same fact. Derive one from the other, and
  replace the inline `rcases Int.units_eq_one_or` proofs of it.
- [ ] One-spin facts are spread over three places: `sum_units_int_mul_exp` (`GibbsMeasure`),
  `sum_units_int_exp_mul` (`GibbsMeasureNested`) and the model-free
  `integral_count_tilted_spin_eq_tanh` (`Talagrand/Hanen`). Put them beside each other in
  `Gibbs/CavityIdentity.lean`.
- [ ] `integral_count_tilted_cavity_units` proves its numerator and denominator by two copies of
  the same `calc`. Extract the common step.
- [ ] If a second user appears: "a jointly continuous family converges uniformly on a compact set
  as its parameter converges", now a `have` block in `tendsto_log_sum_exp_curieWeiss_succ_sub`.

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
