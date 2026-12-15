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
  *Local check 2026-12-14:* both books build in full with that commit (Talagrand about 135 minutes
  with 6 jobs, Zdeborová under 3).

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


### Section 1.5 (the field-theoretic computation): open items

- [ ] **Exercise 1.3 and the complex saddle point.** The contour deformation behind
  `Φ = extr g` is not formalized; the exact limit is proved by counting and agrees with the extremum
  of `g` (Theorem `action-extremum`). To do: Part I of the exercise (mean value property of
  holomorphic functions, so no local extrema; Mathlib has the maximum modulus principle and Cauchy
  integral formula), then the steepest-descent asymptotics of `∫_γ h e^{λ f}`.
- [ ] **Dual representation on a finite state space** (generalizes
  `Real.binEntropy_eq_iInf_mul_add_log_two_mul_cosh`, which is the case `Ω = ℤˣ`):
  `∑ a, negMulLog (p a) = ⨅ y : Ω → ℝ, (∑ a, p a * y a + log ∑ a, exp (-y a))`. The inequality is
  `integral_add_sum_negMulLog_le_log_sum_exp`; equality at `y = -log p` when `p > 0`; the infimum
  is approached on the boundary otherwise. Gives Potts and `q`-ary models. No caller yet.
- [ ] **Vector order parameter** (higher dimension). `∑ i, binEntropy ((1 + m i) / 2) =
  ⨅ y : ι → ℝ, ∑ i, (y i * m i + log (2 cosh (y i)))` (an infimum of a separable sum), and the
  stationarity equations of `½ mᵀJm + h·m + ŷ·m + ∑ i log (2 cosh (ŷ i))` for symmetric `J`:
  `ŷ = -(J m + h)` and `m = tanh (J m + h)` coordinatewise. The scalar Curie--Weiss action is
  `J = (β/N)·𝟙𝟙ᵀ` restricted to constant `m`. This is the naive mean field of
  `SpinGlasses/MeanField.lean` (whose bound is the weak-duality half) and the TAP/Hopfield
  setting. No caller yet.
- [ ] **Cramér form.** `binEntropy ((1 + t) / 2) = log 2 - I(t)` with `I = (log cosh)^*` the
  Cramér rate function of a fair sign (`+∞` outside `[-1, 1]`). State it with the `EReal` rate
  function of `GartnerEllis.lean` (the bridge item under Review feedback), then for a general
  two-point law through `klDiv`, then for a probability measure on a finite-dimensional space
  (Legendre transform of the cumulant generating function equals the least relative entropy at
  fixed mean).
- [ ] **Fourier coefficients on the circle.** State `choose_mul_two_pi_eq_integral_cos_pow` with
  Mathlib's `fourierCoeff` on `AddCircle (2 * π)` instead of an interval integral, and for general
  site weights: `∑_σ 1[∑σ = k] ∏ w i (σ i)` is the `k`-th Fourier coefficient of
  `∏ i (w i 1 e^{iθ} + w i (-1) e^{-iθ})`. No caller yet.
- [ ] **Finish the `log (2 cosh x)` clean-up.** `Real.log_two_mul_cosh` is now the one statement;
  inline copies remain in `Replica/Moments/RealMomentGuerra.lean`,
  `DecoupledSystems/SKFirstMoment.lean`, `Hopfield/CurieWeiss/PartitionBounds.lean`,
  `Hopfield/CurieWeiss/Cavity.lean` and the two `hl1`/`hl2` steps of
  `Real.log_two_sub_binEntropy_tanh`. Migrate them (each sits inside a larger `simp`/`rw`).
- [ ] **Model-free one-spin sums.** `Real.log_two_sub_binEntropy_tanh`'s file has private
  `log_sum_exp_oneSpin` and `oneSpin_gibbsFunctional`, which restate `sum_units_int_exp_mul`
  (`SpinGlasses/Gibbs/GibbsMeasureNested.lean`) and `integral_count_tilted_spin_eq_tanh`
  (`Talagrand/Hanen`). `ForMathlib` cannot import `SpinGlasses`, so move the model-free fact to
  `ForMathlib/Algebra/BigOperators/HypercubeProduct.lean` first (keeping the old name as an alias
  would be a parallel name; migrate callers instead).

### Hypothesis audit and further generalizations (Sections 1.5--2.1, 2026-12-15)

Audit: every Lean hypothesis of the theorems added for Sections 1.5, 1.6, Appendix 1.A--1.C and 2.1
was compared with the notes. Hypotheses that the notes derive or that the proof does not need were
removed:
- `abs_integral_sinh_div_integral_cosh_sub_tanh_le`: `MemLp X 2` is now derived from `|X| ≤ 1`; only
  measurability remains. The Curie--Weiss corollary needs no hypothesis.
- Lemma 5 (`ReweightedMean.lean`): `MemLp W 2` is now derived from `|W - c| ≤ D`, `D ∈ L²`.
- `Real.tanh_mul_add_eq_and_mul_one_sub_sq_eq_one_iff`: `1 < β` weakened to `0 < β`.
- `variance_log_sum_exp_inner_le` and the i.i.d. version: `Nonempty α` removed (empty sum gives `log 0 = 0`).
Kept: `|t| ≤ 1` in the dual entropy and `|m| ≤ 1` in the action (real `⨅` of an unbounded-below family
is `0`); `0 ≤ L` and `0 < a` in Lemma 5 (`L < 0` forces `W = c`, so the bound is true but needs a separate
argument; `a > 0` is the book's `cosh ≥ 1`); `0 < N` in Exercise 1.1 (equality at `N = 0`).
The assumptions of `tendsto_integral_last_spin_curieWeiss` (`hmax`, `huniq`) are the notes' "if `S̄`
concentrates"; the concentration itself is derived in `Concentration.lean`, not assumed.

- [ ] **Self-averaging beyond Gaussian fields.** `variance_log_sum_exp_inner_le` holds for any Gaussian
  law on any finite-dimensional inner product space. Next: (i) the Gaussian concentration form
  `P(|F - 𝔼F| > t) ≤ 2 exp (-t² / (2 ‖T‖² R²))` (the notes' "exponentially low", `GaussianConvexConcentration.lean`
  has the machinery); (ii) fields with a general covariance `Γ` (`T = Γ^{1/2}`) and a non-centred mean `m`,
  already allowed by the lemma but not stated for `Measure.pi`; (iii) non-Gaussian i.i.d. fields
  (Efron--Stein: `Var ≤ ∑ᵢ 𝔼 Var_i`, Exercise 2.1), which needs the bounded-difference form
  `|F(h) - F(h')| ≤ β |h_i - h'_i|`; (iv) a spin system on any finite set (Potts, Hopfield patterns)
  is already covered by `α` arbitrary.
- [ ] **Theorem 5 and Lemma 5 in higher dimension.** Vector `X` in a Hilbert space with the linear form
  `⟪w, X⟫`; replace `tanh` by the softmax for `q`-state spins (Potts cavity, Exercise 1.6 (c)).
- [ ] **Free energy density.** `FreeEnergyDensity.*` is stated for `exp (-β H x)` on a finite type. Extend to
  a measure (`TiltedZeroTemperature.lean` has the derivative `hasDerivAt_log_integral_exp_neg_mul`) so that
  continuous spins and Gaussian models are covered.
- [ ] **Duplicates seen while searching for Section 2.1.**
  (1) `SpinGlasses.integral_sq_sub_integral_le_of_log_sum_exp` (`Gaussian/LogSumExpConcentration.lean`,
  Panchenko Theorem 1.2, `Var ≤ 2 v`, proved by interpolation) is implied, with the better constant `v`,
  by `variance_log_sum_exp_inner_le` once a centred Gaussian vector is written as `g a = ⟪v a, x⟫`
  (`GaussianCholesky.lean`). Derive it and shorten the interpolation file where the sub-Gaussian bound is
  not needed. (2) `Real.one_add_tanh_div_two_eq_sigmoid` and `Optimization/Renormalization/Activation.lean`
  `logistic_eq_half_add_half_tanh` state the same identity; migrate the latter to the former.
  (3) `map_pi_eq_stdGaussian` is rescaled by hand in `StdGaussianDirection.lean` and `ExpSq.lean`; use
  `map_toLp_pi_gaussianReal`. (4) The Gaussian Poincaré inequality had no caller before Theorem 7;
  `SKVariance`-type bounds elsewhere (`Perceptron/EmpiricalVariance.lean`) could use
  `variance_log_sum_exp_sum_mul_pi_gaussianReal_le`.

### Generalizing the Section 1.6 / Appendix results (review of own theorems)

- [x] **Lemma 5 with a dominating function.** *Done:* `abs_integral_mul_div_integral_sub_integral_le_sqrt_integral_sq`
  needs only `|W - c| ≤ D`; the printed real-variable form is a corollary. A vector-valued `X` is the
  same corollary with `D = L ‖X - 𝔼X‖`, written as an application when a caller appears.
- [ ] **Lemma 5 on a finite measure.** Divide by the mass; kept for probability measures because
  every caller is one.
- [ ] **Theorem 5, vector version.** Replace `β X + h` by a linear form `⟪w, X⟫ + h` on a Hilbert
  space (constant `‖w‖`); needed for the Hopfield/multi-species cavity step. No caller yet.
- [ ] **Theorem 5 without `|X| ≤ 1`.** The constant uses `cosh (|β| + |h|)`; for `|X| ≤ B` it is
  `2 |β| cosh (|β| B + |h|)`. Keep `B = 1` (Curie--Weiss).
- [x] **`sinh`/`cosh` Lipschitz bounds** are stated once, on `[-M, M]`, in `LipschitzBounds.lean`.
  The other mean-value-theorem copies are bounds for *different* functions (`tanh`, `log cosh`,
  `sech`, `tanh⁴`), so they are not duplicates; a single lemma "`f` Lipschitz on `[-M, M]` if
  `|f'| ≤ K` there" would shorten all of them (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`
  with `Icc` is the common shape). To do: add it and migrate (needs care with `abs_inv_cosh_sub_le`,
  which is global).
- [ ] **Spinodal lemma.** Generalization to any odd `C²` `f` is `β f'(f⁻¹ x) = 1`; kept for `tanh`
  (no second caller). `1 < β` is used only through `0 < β`; weaken if a caller needs it.
- [ ] **Fluctuation--dissipation (Lemma 6) as an almost-everywhere bound.** The book's a.e. claim
  does not follow (errata); what follows is a measure bound by Markov's inequality,
  `|{t ∈ [a, b] : Var_t > K}| ≤ 2B / K`. Add if a caller needs it.
- [ ] **Curie--Weiss specialization of Lemma 6** (`X = N S̄`, `B = N`): state
  `∫ Var(S̄) d(βh) ≤ 2 / N` for `count.tilted`; needs the identification of the tilt in `βh` with the
  Curie--Weiss weight.
- [ ] **Theorem 6 (free entropy by the cavity method)** with Stolz--Cesàro: the Lean proof of
  `Φ = max φ̃` (Section 1.4) goes through the Section 1.2 counting argument, not through Lemmas 5,
  6. A second proof by the book's route needs the a.e.-in-`h` concentration (previous items) plus
  continuity in `h`.
- [ ] **Appendix 1.A (1.27)--(1.28).** `f = e - s/β` from `∂_β (β f) = e` and `∂_β f`; stated for the
  general Gibbs measure through `hasDerivAt_log_sum_exp` (finite) and
  `hasDerivAt_log_integral_exp_neg_mul` (measure).
- [ ] **Appendix 1.B (1.29)--(1.31).** Envelope formulas `m* = -∂_h f`, `e = -m*(m*/2 + h)`,
  `s = H(m*)`; Taylor expansion `φ = log 2 + (β - 1) m²/2 + O(m⁴)` (`QuadraticTaylor.lean`); critical
  slowing down of `m ↦ tanh (β m)` (`TanhFixedPoint.lean`).
- [ ] **Exercises 1.2--1.4, 1.6, and 1.5 (b).** Laplace (Mathlib `integral_gaussian`); Metropolis
  detailed balance (`ProbabilityTheory.Kernel.IsReversible`, with the Boltzmann weight); Glauber
  kernel reversible w.r.t. the Curie--Weiss measure (uses `curieWeiss_spin_conditional_prob`);
  Potts (finite-state dual, Section 1.5 items).

### Duplicates and generalizations found while searching for Section 1.6 and the appendices

- [ ] **Covariance bound lives in a Gibbs file.** `MeasureTheory.abs_integral_mul_sub_integral_mul_integral_le`
  (`ForMathlib/Probability/Gibbs/ReplicaSegment.lean`) is a model-free Cauchy--Schwarz bound for a
  covariance, now also used by Lemma 5 (`ReweightedMean.lean`). Mathlib has `covariance` but no such
  bound. State `|cov[X, Y; μ]| ≤ √Var X * √Var Y` in a `ForMathlib/Probability/Moments` file, derive the
  existing statement from it, and import that file from `ReplicaSegment`.
- [ ] **One mean-value argument, five copies.** The `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`
  step is repeated in `abs_tanh_sub_tanh_le`, `abs_log_cosh_sub_log_cosh_le`
  (`Analysis/SpecialFunctions/Tanh.lean`), `abs_inv_cosh_sub_le`, `abs_tanh_pow_four_sub_le`
  (`LipschitzBounds.lean`), and now for `sinh`, `cosh` (`LipschitzBounds.lean`). State once
  `|f x - f y| ≤ M |x - y|` from `HasDerivAt f (f' t) t` and `|f' t| ≤ M` on a convex set (Mathlib has
  `LipschitzWith` versions on all of `ℝ`) and instantiate it.
- [ ] **Log-partition derivative, finite and measure forms.** `hasDerivAt_log_sum_exp`,
  `hasDerivAt_log_sum_exp_path` (`Gibbs/GibbsMeasure.lean`) are the counting-measure cases of
  `MeasureTheory.hasDerivAt_log_integral_exp_neg_mul` (`Measure/TiltedZeroTemperature.lean`). Needed for
  Appendix 1.A, (1.27): `e_N = ∂_β(β f_N)`. Check whether the finite form can be derived from the measure
  form and removed, or the reverse.
- [x] **Exercise 1.1 lower bound and the spinodal lemma.** *Done 2026-12-15:*
  `Nat.exp_mul_binEntropy_lt_succ_mul_choose` is derived from the Stirling form (the notes'
  largest-term argument was not needed), and the spinodal lemma sits in `TanhFixedPoint.lean`.

### Duplicates and generalizations found while searching for Section 1.4
- [ ] The Curie--Weiss weight `β/(2N) (∑ σ)² + h ∑ σ` is written out in full in most files of
  `Hopfield/CurieWeiss/`. Name the energy once, restate `cwMagLaw` with it, and migrate callers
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

- [x] **Section 1.6 and Appendices 1.B, 1.C (2026-12-15).** Exercise 1.1 lower bound
  (`Nat.exp_mul_binEntropy_lt_succ_mul_choose`, from the Stirling form); Exercise 1.5 (a) heat-bath
  probability (`SpinGlasses.curieWeiss_spin_conditional_prob`, `Real.exp_add_div_exp_add_add_exp_sub`,
  `Real.one_add_tanh_div_two_eq_sigmoid`); spinodal double root
  (`Real.tanh_mul_add_eq_and_mul_one_sub_sq_eq_one_iff`); Lemma 5 for a dominating function
  (`ReweightedMean.lean`); Theorem 5 for any bounded variable and its Curie--Weiss corollary
  (`TanhMeanFieldEstimate.lean`, `CurieWeiss/MeanFieldEstimate.lean`, with `sinh`/`cosh` Lipschitz
  bounds in `LipschitzBounds.lean`); Lemma 6 for any bounded variable
  (`FluctuationDissipation.lean`, from Mathlib's `variance_tilted_mul`). Errata remarks
  `exercises-misprints`, `appendix-phase-misprints`, `appendix-cavity-misprints`. Checks recorded in
  the report of that date.

- Section 1.5: the dual representation of the entropy
  (`Real.binEntropy_eq_iInf_mul_add_log_two_mul_cosh`, including `t = ±1`), `lim N⁻¹ log Z_N =
  sup_m inf_m̂ g` for every real `β`, `h` and any family of finite index types
  (`SpinGlasses.tendsto_inv_card_mul_log_sum_exp_curieWeiss_eq_sSup_iInf`), the stationary points of
  `g` and its values `φ` and `φ̃`, and `C(N, j)` as a Fourier integral
  (`choose_mul_two_pi_eq_integral_cos_pow_mul_cos`), with blueprint section and two errata remarks.
  All new theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Duplicate removed: `integral_log_two_cosh_sqrt_eq` (Perceptron) re-proved the middle step of
  `perceptronRSFunctional_eq_log_two_add` and its integrability block; both now follow from the
  general `MeasureTheory.integral_log_two_mul_cosh` (any probability measure), and the lemma moved
  to the earlier file under the same name.
- Section 1.4: the one-added-spin identities (moved to the model-free `Gibbs/CavityIdentity.lean`),
  (1.18), the exact `⟨S₀⟩` and `Z_{N+1}/Z_N`, a law of large numbers for functions of the
  magnetization, `log (Z_{N+1}/Z_N) → Φ` for all real `β`, `h` (coexistence included),
  `⟨S₀⟩ → m*` under a unique maximizer, the Cesàro step, blueprint section and four errata.
  All new theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Section 1.4, kept as is: `Fin N` (a ratio `Z_{N+1}/Z_N` is a statement about a sequence);
  `max φ̃ = max φ` needs `β ≥ 0`. Appendix 1.C is not formalized: its conclusions are proved by
  the route above.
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

- Section 1.5: `iInf_curieWeiss_action_eq` keeps `|m| ≤ 1`. Outside it the infimum is `-∞`, and
  Lean's real `⨅` of an unbounded-below family is `0`, so the statement would be false. The theorem
  is already stated for all real `β` and `h`, and for families of finite index types instead of
  `Fin N`. The complex contour argument is not formalized (open item above).
- `tendsto_inv_mul_log_sum_exp_sq_add` keeps its grid-point proof. The mean-field bound would give a
  second lower bound, but `tendsto_inv_mul_log_of_le_of_le_sqrt_mul` would lose its only caller, and
  the per-fibre Stirling bound is still needed for the large deviation statements.
- The Curie--Weiss uniqueness lemmas keep `0 ≤ β`: the notes assume it, and dropping it needs a new
  version of `tanh_mul_add_eq_of_isMaxOn`.
- The real-line Gärtner--Ellis lower bounds keep probability laws, as in the notes. The dual-space
  versions already cover finite nonzero measures.
- The extended-real Gärtner--Ellis theorem assumes convexity and lower semicontinuity of the
  cumulant; it goes beyond the notes and the blueprint says so.
