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
  *Review 2026-12-14:* commit `7f74f034` gives each pretty-printer run its own name-generator prefix (`withFreshBinderIds` in `book/typstverso/ExportLean.lean`, recorded in `VENDORED.md` and `lml-changes.patch`). Tick this item only after a CI run of the book build passes.

### Review feedback (2026-12-14, plan conformance of `f530c5d0..87be8373`)

Source inspection only; nothing was compiled. Full report: `docs/agent_reports/20261214_agent1_plan_conformance_review.md` in the autoform workspace. Ranked:

- [x] **Curie–Weiss (4.14) proved twice.** *Done 2026-12-14 (agent 5): `gibbs_mass_le_of_le` in `Concentration.lean` now takes any `Fintype ι`; `gibbs_mass_le_of_le_card` deleted, its caller `curieWeiss_ldp_upper` and `tendsto_gibbs_mass_of_lt` use the one lemma. Still open: restating the `Fin N` `tendsto_gibbs_mass_*` theorems for families `ι n` along a filter and sharing the grid-point step with `curieWeiss_ldp_upper`.* `gibbs_mass_le_of_le` (`CurieWeiss/Concentration.lean:35`, `Fin N`) and `gibbs_mass_le_of_le_card` (`CurieWeiss/LargeDeviations.lean:42`, any `Fintype ι`) have the same statement and proof. Keep the `ι` version under the old name in `Concentration.lean`. Then restate the `Fin N`-only `tendsto_gibbs_mass_*` results for a family `ι n` along a filter. One core lemma can serve them and `curieWeiss_ldp_upper`: a uniform gap `φ ≤ Φ − c` on `S ∩ [−1, 1]` gives eventual mass `≤ exp (−N b)` for every `b < c`.
- [x] **One spelling for the magnetization law.** *Done 2026-12-14 (agent 5): `cwBoltzmann` (a one-line wrapper with one user) is inlined into `cwMagLaw`; `curieWeiss_ldp_upper`/`_lower` are now stated with `cwMagLaw (ι n) β h₀`; the private bridge is public as `cwMagLaw_apply` (mass = the ratio of sums of `Concentration.lean`). The `⊤` σ-algebra stays inside `cwMagLaw`: the default product σ-algebra on `ι → ℤˣ` (from `Units.instMeasurableSpace`) is not discrete, so `[DiscreteMeasurableSpace (ι → ℤˣ)]` binders would not be satisfiable by instance search.* `cwBoltzmann` and `cwMagLaw` (`LargeDeviations.lean:109, 117`) install `⊤` through `letI`. Meanwhile `curieWeiss_ldp_upper`/`_lower` inline the same `map`, and `Concentration` uses a ratio of sums. Delete the two definitions and state everything with `[MeasurableSpace (ι → ℤˣ)] [DiscreteMeasurableSpace (ι → ℤˣ)]` binders and the inline Mathlib expression, or keep one and use it everywhere.
- [ ] **(1.14) statement carries no large-deviation content.** `curieWeiss_freeEntropy_sub_eq_sSup_legendre` (`LargeDeviations.lean:377`) is an algebraic identity: `h'm − (Φ₀ − φ₀ m) = φ_{h'} m − Φ₀`. Prove it directly with `sSup_sub_add_const_image`, or restate it as the Varadhan limit of `N⁻¹ log ∫ exp (N h' m) d(law)`.
- [x] **Gibbs variational inequality in three forms.** *Done 2026-12-14 (agent 5): `MeasureTheory.integral_le_log_integral_exp` now assumes only `Integrable A` and `Integrable (exp ∘ A)` and lives in `CGFConvex.lean` as the `t = 1` case of `mul_integral_le_cgf`; the tilted form in `SplitDifference.lean` is now its corollary; the `GibbsVariational` docstring names both special cases. The tilted form was not derived from the general trial-measure theorem because that needs `SigmaFinite μ` and integrability of `e` under the tilt.* The forms are `InformationTheory.integral_sub_integral_llr_le_log_integral_exp` (`GibbsVariational.lean:65`, general trial measure), `MeasureTheory.integral_tilted_le_log_integral_exp_add_sub_log_integral_exp` (`SplitDifference.lean:74`) and `MeasureTheory.integral_le_log_integral_exp` (`TiltedSecondOrder.lean:70`, bounded `A`). Make the general theorem the reference and cross-reference the docstrings. Restate the third with integrability instead of boundedness, as the `t = 1` case of `ProbabilityTheory.mul_integral_le_cgf`.
- [x] **Small duplicates.** *Done 2026-12-14 (agent 5) (the `bddAbove` pair done the same day by agent 2: both now follow from the new `BddAbove.image_sub_of_bddBelow` in `ForMathlib/Algebra/Order/Group/BddAboveImageSub.lean`; the private `curieWeiss_zero_field_rate_bddAbove` in `CurieWeiss/Legendre.lean` is kept, since its proof is the two-line compact-image argument for a continuous function and does not go through either lemma): `eq_smul_id_real` deleted (its two uses in `sSup_sub_legendre_real_eq` use `map_smul` directly; the private GartnerEllis helper stays private); `cgf_tilted_eq_log_integral_exp_sub` deleted, callers and the diluted blueprint use `ProbabilityTheory.cgf_tilted`.* `eq_smul_id_real` (`Convex/Legendre.lean:348`) and the private `coe_continuousLinearMap_real_eq_mul` (`GartnerEllis.lean:742`) are both `ContinuousLinearMap.ext_ring`. `bddAbove_sub_of_isCompact_continuousOn_lowerSemicontinuousOn` (`VaradhanLDP.lean:39`) and `bddAbove_sub_image_of_isCompact` (`Legendre.lean:61`) should both follow from `BddAbove (g '' s) → BddBelow (f '' s) → BddAbove ((g − f) '' s)`. `cgf_tilted_eq_log_integral_exp_sub` (`LogPartitionRemovedTerm.lean:82`) is now an alias of `ProbabilityTheory.cgf_tilted`; move its two callers and its blueprint reference (`spinglasses_talagrand_diluted.tex`) to `cgf_tilted` and delete it.
- [ ] **Removable hypothesis.** `hf_top : ∀ᵐ x ∂μ, f x ≤ f x₀` in `tendsto_integral_tilted_mul_atTop` (`TiltedLaplace.lean:82`) and its three ratio corollaries follows from `hf_cont` and `hsep`, as in `87be8373` for `LaplaceMethod`.
- [x] **Taylor file.** *Done 2026-12-14 (agent 5), partly: `isLittleO_sub_taylor_two_of_contDiffOn` is now a 10-line corollary of Mathlib's `taylor_isLittleO`. The `HasDerivWithinAt`/`HasDerivAt` forms are kept: they need `f''` only at `x₀` (Mathlib's Taylor theorem needs `C²`), and `Convex.isLittleO_pow_succ_real` is the first-order step lemma, not the same statement.* `isLittleO_sub_taylor_two_of_contDiffOn` (`QuadraticTaylor.lean:142`) is Mathlib's `taylor_isLittleO` at `n = 2`. The one-variable `isLittleO_sub_taylor_two_of_hasDerivWithinAt` (`:95`) is Mathlib's `Convex.isLittleO_pow_succ_real`. Keep only the Fréchet versions, which need second-order differentiability at the point only.
- [ ] **Docstrings and placement.** `tendsto_setIntegral_exp_mul_div_exp_mul_sqrt_atTop` (`LaplaceMethod.lean:144`) still mentions the bound removed in `87be8373`. `integral_pi_bernoulliMeasure_prod_spin` (`SpinGlasses/MeanField.lean:46`) is model-free and belongs in `ForMathlib` next to the Bernoulli lemmas of `LogLikelihoodRatio.lean`. Two files named `MeanField.lean` (`SpinGlasses/` and `CurieWeiss/`) are uninformative; consider `SpinGlasses/HypercubeMeanFieldBound.lean`.
- [ ] **Optional.** *Declined 2026-12-14 (agent 5): no theorem needs it yet; the real `sSup` conjugate (needs bounded-above images, used for Fenchel--Moreau on `[-1, 1]`) and the `EReal` rate function (allows `+∞`, needed by Gärtner--Ellis) are different objects.* Add a bridge lemma between the real `sSup` conjugate of `Convex/Legendre.lean` and the `EReal` `⨆` rate function of `GartnerEllis.lean`, plus a conversion between the LDP-bound shapes of `VaradhanLDP` and the Gärtner–Ellis conclusions. Then the two developments can be chained without restating.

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
