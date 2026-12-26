/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral

/-!
# The self-consistent equation of ridge regression

For a measure `μ` on `[0, ∞)` with `∫ s / (s + 1) ∂μ (s) < ∞`, the spectrum of a covariance, the
effective ridge regularisation `ν` solves `α ν - λ = ν ∫ s / (s + ν) ∂μ (s)`, where `α` is the
number of samples per dimension and `λ` the ridge penalty. For the normalised spectrum of a `d × d`
matrix `Ω` the right-hand side is `ν / d · tr (Ω (Ω + ν)⁻¹)`. The integrability condition holds for
every finite measure and for the counting measure of the eigenvalues of a trace-class operator.

The solution is `MeasureTheory.effectiveRegularization μ id α λ`, see
`MeasureTheory.ridge_selfConsistent_iff`. That definition allows a function `ξ ≥ 0` on any measure
space, and also `λ = 0`. Most statements below are its case `ξ = id`, written with the equation in
place of the solution.

## Main results

* `MeasureTheory.ridge_selfConsistent_iff`: `ν` solves the equation iff it is the effective
  regularisation.
* `MeasureTheory.existsUnique_ridge_selfConsistent`: for `α, λ > 0` there is exactly one
  solution `ν > 0`.
* `MeasureTheory.ridge_selfConsistent_lt_of_lt_penalty`, `..._lt_of_lt_sampleRatio`: the solution
  increases with `λ` and decreases with `α`.
* `MeasureTheory.div_le_ridge_selfConsistent`, `MeasureTheory.ridge_selfConsistent_le`:
  `λ / α ≤ ν ≤ (λ + ∫ s ∂μ) / α`.
* `MeasureTheory.div_le_sub_integral_div_add_sq`: `α - ∫ (s / (s + ν))² ∂μ ≥ λ / ν > 0`.
* `MeasureTheory.existsUnique_ridgeless`, `MeasureTheory.integral_div_add_ne_of_le`: without
  penalty there is a positive solution iff `α < μ (0, ∞)`.
* `MeasureTheory.tendsto_ridge_selfConsistent_nhdsGT_zero`: the solution converges to the
  ridgeless one as `λ → 0`.
* `MeasureTheory.integral_div_add_le_mean_div`, `MeasureTheory.le_one_sub_div_mul_mean`: Jensen
  bounds in terms of the mean of a probability spectrum.
* `MeasureTheory.inv_sub_one_le_of_integral_div_add_eq_inv`: structure in the weight spectrum
  cannot lower the learning curve (Zavatone-Veth thesis, Lemma 12.4.1).
* `MeasureTheory.eq_const_mul_of_integral_div_add_map_eq`: the ridgeless solution is homogeneous
  in the spectrum.
* `MeasureTheory.tendsto_add_prod_ridgeless_div_prod_scale`,
  `MeasureTheory.ridgeless_div_le_one_sub_inv_mul_mean`: large weight scales (Zavatone-Veth thesis,
  Lemma 12.6.1).
* `MeasureTheory.ridge_selfConsistent_dirac_one_iff`: the isotropic case.

## References

* F. Bach, *High-dimensional analysis of double descent for linear regression with random
  projections*, SIAM Journal on Mathematics of Data Science 6 (2024).
* T. Hastie, A. Montanari, S. Rosset and R. Tibshirani, *Surprises in high-dimensional
  ridgeless least squares interpolation*, Annals of Statistics 50 (2022).
-/

@[expose] public section

open Set Filter Topology

namespace MeasureTheory

variable {μ : Measure ℝ} {α lam ν : ℝ}

/-- A finite spectrum satisfies the integrability condition of the effective dimension. -/
theorem integrable_div_add_one [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    Integrable (fun s => s / (s + 1)) μ :=
  integrable_div_add_of_isFiniteMeasure aemeasurable_id hμ one_pos

private theorem measure_support_id (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    μ (Function.support (id : ℝ → ℝ)) = μ (Ioi 0) := by
  refine measure_congr ?_
  filter_upwards [hμ] with s hs
  exact ⟨fun h => lt_of_le_of_ne hs (Ne.symm h), fun h => ne_of_gt h⟩

/-- As `ν → 0` the effective dimension tends to the mass of the positive part of the spectrum,
the rank. -/
theorem tendsto_integral_div_add_nhdsGT_zero [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    Tendsto (fun ν => ∫ s, s / (s + ν) ∂μ) (𝓝[>] 0) (𝓝 (μ.real (Ioi 0))) := by
  rw [measureReal_def, ← measure_support_id hμ]
  exact tendsto_integral_div_add_nhdsGT_zero_of_support (ξ := id) hμ
    (integrable_div_add_one hμ) (measure_ne_top _ _)

/-- A spectrum with a nonzero effective dimension charges the positive numbers. -/
theorem measure_Ioi_ne_zero_of_integral_div_add_ne_zero (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h : ∫ s, s / (s + ν) ∂μ ≠ 0) : μ (Ioi 0) ≠ 0 := fun h0 => by
  refine h (integral_eq_zero_of_ae ?_)
  filter_upwards [hμ, measure_eq_zero_iff_ae_notMem.1 h0] with s hs hs'
  rw [le_antisymm (not_lt.1 hs') hs, zero_div, Pi.zero_apply]

/-- The second degree of freedom is at most the first. -/
theorem integral_div_add_sq_le (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν) :
    ∫ s, (s / (s + ν)) ^ 2 ∂μ ≤ ∫ s, s / (s + ν) ∂μ :=
  integral_sq_div_add_le (ξ := id) hμ hν.le (integrable_div_add_of_pos (ξ := id) hμ hμi hν)

/-- The first degree of freedom is at most the rank. -/
theorem integral_div_add_le_measureReal_Ioi [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hν : 0 < ν) : ∫ s, s / (s + ν) ∂μ ≤ μ.real (Ioi 0) := by
  rw [measureReal_def, ← measure_support_id hμ, ← ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top _ _)]
  exact ofReal_integral_div_add_le (ξ := id) hμ (integrable_div_add_one hμ) hν.le

private theorem mul_sub_eq_mul_iff (hν : 0 < ν) (I : ℝ) :
    α * ν - lam = ν * I ↔ I + lam / ν = α := by
  constructor
  · intro h; field_simp; linarith
  · rintro rfl; field_simp; ring

/-- **The self-consistent equation characterises the effective regularisation** of the spectrum
`ξ = id` on `(ℝ, μ)`. -/
theorem ridge_selfConsistent_iff (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hα : 0 < α) (hlam : 0 ≤ lam) (hν : 0 < ν) :
    α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ ↔ effectiveRegularization μ id α lam = ν :=
  (mul_sub_eq_mul_iff hν _).trans (integral_div_add_add_div_eq_iff (ξ := id) hμ hμi
    hα hlam hν)

/-- A positive solution `ν` satisfies `λ ≤ α ν`. -/
private theorem le_mul_of_eq (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hν : 0 < ν)
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ) : lam ≤ α * ν := by
  linarith [mul_nonneg hν.le (integral_div_add_nonneg (ξ := id) hμ hν),
    show ν * ∫ s, id s / (id s + ν) ∂μ = ν * ∫ s, s / (s + ν) ∂μ from rfl]

/-- **The self-consistent equation of ridge regression has exactly one positive solution.** No
moment of the spectrum is needed. It is the equation of the effective regularization
`MeasureTheory.effectiveRegularization` for the spectrum `id` with `α` samples. -/
theorem existsUnique_ridge_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ)
    (hα : 0 < α) (hlam : 0 < lam) :
    ∃! ν, 0 < ν ∧ α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ :=
  (existsUnique_congr fun _ => and_congr_right fun hν => (mul_sub_eq_mul_iff hν _).symm).1
    (existsUnique_integral_div_add_add_div_eq (ξ := id) hμ hμi hα hlam.le (.inl hlam))

/-- **The effective regularisation increases with the penalty.** -/
theorem ridge_selfConsistent_lt_of_lt_penalty (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ)
    {lam' ν' : ℝ} (hlam : 0 ≤ lam) (h : lam < lam') (hν : 0 < ν) (hν' : 0 < ν')
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ)
    (he' : α * ν' - lam' = ν' * ∫ s, s / (s + ν') ∂μ) : ν < ν' := by
  have hlam' : 0 < lam' := hlam.trans_lt h
  have hα : 0 < α := pos_of_mul_pos_left (hlam'.trans_le (le_mul_of_eq hμ hν' he')) hν'.le
  rw [ridge_selfConsistent_iff hμ hμi hα hlam hν] at he
  rw [ridge_selfConsistent_iff hμ hμi hα hlam'.le hν'] at he'
  rw [← he, ← he']
  exact effectiveRegularization_strictMonoOn (ξ := id) hμ hμi hα hlam hlam'.le h

/-- **The effective regularisation decreases with the number of samples.** -/
theorem ridge_selfConsistent_lt_of_lt_sampleRatio (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ)
    {α' ν' : ℝ} (hlam : 0 ≤ lam) (h : α < α') (hν : 0 < ν) (hν' : 0 < ν')
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ)
    (he' : α' * ν' - lam = ν' * ∫ s, s / (s + ν') ∂μ) : ν' < ν := by
  have hα' : 0 < α' :=
    (nonneg_of_mul_nonneg_left (hlam.trans (le_mul_of_eq hμ hν he)) hν).trans_lt h
  rw [ridge_selfConsistent_iff hμ hμi hα' hlam hν'] at he'
  rw [← he', effectiveRegularization_lt_iff (ξ := id) hμ hμi hα' hlam hν]
  exact ((mul_sub_eq_mul_iff hν _).1 he).trans_lt h

/-- **The effective regularisation is at least `λ / α`.** -/
theorem div_le_ridge_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hα : 0 < α) (hν : 0 < ν)
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ) : lam / α ≤ ν :=
  (div_le_iff₀' hα).2 (le_mul_of_eq hμ hν he)

/-- **The effective regularisation is at most `(λ + ∫ s ∂μ) / α`.** -/
theorem ridge_selfConsistent_le (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ)
    (hi : Integrable id μ) (hα : 0 < α) (hν : 0 < ν)
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ) : ν ≤ (lam + ∫ s, s ∂μ) / α := by
  have h1 : ν * ∫ s, s / (s + ν) ∂μ ≤ ∫ s, s ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_div_add_of_pos (ξ := id) hμ hμi hν).const_mul ν) hi ?_
    filter_upwards [hμ] with s hs
    rw [← mul_div_assoc, div_le_iff₀ (add_pos_of_nonneg_of_pos hs hν), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) hs
  rw [le_div_iff₀ hα]
  linarith

/-- **The denominator of the asymptotic bias and variance is positive**:
`α - ∫ (s / (s + ν))² ∂μ ≥ λ / ν`. -/
theorem div_le_sub_integral_div_add_sq (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ)
    (hν : 0 < ν) (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ) :
    lam / ν ≤ α - ∫ s, (s / (s + ν)) ^ 2 ∂μ := by
  have h := integral_div_add_sq_le hμ hμi hν
  have h0 := (mul_sub_eq_mul_iff hν _).1 he
  linarith

/-- The effective dimension decreases strictly when the spectrum is not zero. -/
theorem strictAntiOn_integral_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ)
    (hpos : μ (Ioi 0) ≠ 0) : StrictAntiOn (fun ν => ∫ s, s / (s + ν) ∂μ) (Ioi 0) :=
  fun _ ha _ hb hab => by
  refine integral_div_add_lt_integral_div_add (ξ := id) hμ hμi ha hab
    ((integral_div_add_pos_iff (ξ := id) hμ hμi hb).2 ?_).ne'
  rwa [measure_support_id hμ, pos_iff_ne_zero]

/-- Without penalty and with at least as many samples as the rank, there is no positive
solution. -/
theorem integral_div_add_ne_of_le [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hα : 0 < α)
    (hrank : μ.real (Ioi 0) ≤ α) (hν : 0 < ν) : ∫ s, s / (s + ν) ∂μ < α := by
  have hint := integrable_div_add_one hμ
  have h0 : ¬ 0 < effectiveRegularization μ id α 0 := by
    rw [effectiveRegularization_pos_iff (ξ := id) hμ hint hα le_rfl, measure_support_id hμ]
    rintro (h | h)
    · exact h.false
    · exact h.not_ge ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα.le).2 hrank)
  simpa using (effectiveRegularization_lt_iff (ξ := id) hμ hint hα le_rfl hν).1
    ((not_lt.1 h0).trans_lt hν)

/-- **The ridgeless equation**: with fewer samples than the rank, `∫ s / (s + ν) ∂μ = α` has
exactly one positive solution. -/
theorem existsUnique_ridgeless [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hα : 0 < α)
    (hrank : α < μ.real (Ioi 0)) : ∃! ν, 0 < ν ∧ ∫ s, s / (s + ν) ∂μ = α := by
  have h := existsUnique_integral_div_add_add_div_eq (ξ := id) hμ
    (integrable_div_add_one hμ) hα le_rfl
    (.inr (by rwa [measure_support_id hμ, ENNReal.ofReal_lt_iff_lt_toReal hα.le
      (measure_ne_top _ _)]))
  simpa using h

/-- **The ridgeless limit**: let `ν₀ ≥ 0` be such that the effective dimension is below `α`
after `ν₀`, and equal to `α` at `ν₀` if `ν₀ > 0`. Then the solutions for the penalty `λ` tend to
`ν₀` as `λ → 0`. -/
theorem tendsto_ridge_selfConsistent_nhdsGT_zero (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ)
    {ν₀ : ℝ} (h0 : 0 ≤ ν₀) (hlt : ∀ ν, ν₀ < ν → ∫ s, s / (s + ν) ∂μ < α)
    (heq : 0 < ν₀ → ∫ s, s / (s + ν₀) ∂μ = α) {ν : ℝ → ℝ} (hν : ∀ lam, 0 < lam → 0 < ν lam)
    (he : ∀ lam, 0 < lam → α * ν lam - lam = ν lam * ∫ s, s / (s + ν lam) ∂μ) :
    Tendsto ν (𝓝[>] 0) (𝓝 ν₀) := by
  have hα : 0 < α := (integral_div_add_nonneg (ξ := id) hμ (add_pos_of_nonneg_of_pos h0 one_pos)
    ).trans_lt (hlt _ (lt_add_one ν₀))
  have hκ : effectiveRegularization μ id α 0 = ν₀ := by
    rcases h0.eq_or_lt with rfl | hpos
    · refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ν hν => ?_)
        (effectiveRegularization_nonneg _ _ _ _)
      exact (effectiveRegularization_le_iff (ξ := id) hμ hμi hα le_rfl hν).2
        (by simpa using (hlt ν hν).le)
    · exact (integral_div_add_add_div_eq_iff (ξ := id) hμ hμi hα le_rfl hpos).1
        (by simpa using heq hpos)
  rw [← hκ]
  refine (tendsto_effectiveRegularization_nhdsGT_zero (ξ := id) hμ hμi hα).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (ridge_selfConsistent_iff hμ hμi hα (le_of_lt hlam) (hν lam hlam)).1 (he lam hlam)

/-- **Jensen bound on the effective dimension** (tangent line of the concave `s ↦ s / (s + ν)`):
for a probability spectrum with mean `m`, `∫ s / (s + ν) ∂μ ≤ m / (m + ν)`. -/
theorem integral_div_add_le_mean_div [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hi : Integrable id μ) (hν : 0 < ν) :
    ∫ s, s / (s + ν) ∂μ ≤ (∫ s, s ∂μ) / ((∫ s, s ∂μ) + ν) := by
  set m := ∫ s, s ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae hμ
  have hmν : 0 < m + ν := add_pos_of_nonneg_of_pos hm0 hν
  have hsub : Integrable (fun s => s - m) μ := hi.sub (integrable_const m)
  have htan : ∫ s, (m / (m + ν) + ν / (m + ν) ^ 2 * (s - m)) ∂μ = m / (m + ν) := by
    have h0 : ∫ s, (s - m) ∂μ = 0 := by
      rw [integral_sub (f := fun s => s) hi (integrable_const m), integral_const, probReal_univ,
        one_smul, ← hm, sub_self]
    rw [integral_add (integrable_const _) (hsub.const_mul _), integral_const_mul, h0, mul_zero,
      add_zero, integral_const, probReal_univ, one_smul]
  refine (integral_mono_ae (integrable_div_add_of_pos (ξ := id) hμ
    (integrable_div_add_one hμ) hν) ((integrable_const _).add (hsub.const_mul _)) ?_).trans_eq htan
  filter_upwards [hμ] with s hs
  have hsν : 0 < s + ν := add_pos_of_nonneg_of_pos hs hν
  have h : m / (m + ν) + ν / (m + ν) ^ 2 * (s - m) - s / (s + ν) =
      ν * (s - m) ^ 2 / ((s + ν) * (m + ν) ^ 2) := by
    field_simp
    ring
  exact sub_nonneg.1 (h ▸ by positivity)

/-- **The effective regularisation is at most `(1 - p) / p` times the mean of the spectrum**, where
`p` is the effective dimension (Zavatone-Veth thesis, Appendix G.2, with `p = 1 / α`). -/
theorem le_one_sub_div_mul_mean [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hi : Integrable id μ) (hν : 0 < ν) {p : ℝ} (hp : 0 < p) (he : ∫ s, s / (s + ν) ∂μ = p) :
    ν ≤ (1 - p) / p * ∫ s, s ∂μ := by
  have h := he ▸ integral_div_add_le_mean_div hμ hi hν
  have hmν : 0 < (∫ s, s ∂μ) + ν := add_pos_of_nonneg_of_pos (integral_nonneg_of_ae hμ) hν
  rw [le_div_iff₀ hmν] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

/-- **With a positive effective dimension below one mode per sample, the second degree of freedom
is strictly smaller than the first.** -/
theorem integral_div_add_sq_lt (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν)
    (h : ∫ s, s / (s + ν) ∂μ ≠ 0) :
    ∫ s, (s / (s + ν)) ^ 2 ∂μ < ∫ s, s / (s + ν) ∂μ := by
  refine (integral_div_add_sq_le hμ hμi hν).lt_of_ne fun heq => h ?_
  have hi : Integrable (fun s => s / (s + ν)) μ :=
    integrable_div_add_of_pos (ξ := id) hμ hμi hν
  have hr : ∀ᵐ s ∂μ, 0 ≤ s / (s + ν) ∧ s / (s + ν) < 1 := by
    filter_upwards [hμ] with s hs
    have hsν : 0 < s + ν := add_pos_of_nonneg_of_pos hs hν
    exact ⟨div_nonneg hs hsν.le, (div_lt_one hsν).2 (lt_add_of_pos_right s hν)⟩
  have hi2 : Integrable (fun s => (s / (s + ν)) ^ 2) μ := by
    refine hi.mono' (hi.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hr] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_of_le_one hs.1 hs.2.le two_ne_zero
  have hzero : (fun s => s / (s + ν) - (s / (s + ν)) ^ 2) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hi.sub hi2)).1 ?_
    · filter_upwards [hr] with s hs
      exact sub_nonneg.2 (pow_le_of_le_one hs.1 hs.2.le two_ne_zero)
    · simp only [Pi.sub_apply]
      rw [integral_sub hi hi2, heq, sub_self]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hr, hzero] with s hs h0
  have h1 : s / (s + ν) * (1 - s / (s + ν)) = 0 := by
    rw [mul_one_sub, ← sq]; exact h0
  exact (mul_eq_zero.1 h1).resolve_right (sub_pos.2 hs.2).ne'

/-- **Structured weights cannot do better than isotropic ones** (Zavatone-Veth thesis, the
inequality behind Lemma 12.4.1). If `∫ s / (s + ν) ∂μ = 1 / α` with `α > 1`, and
`m = 1 - α ∫ (s / (s + ν))² ∂μ`, then `m > 0` and `(α - 1)⁻¹ ≤ (1 - m) / m`. -/
theorem inv_sub_one_le_of_integral_div_add_eq_inv [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hν : 0 < ν) (hα : 1 < α) (he : ∫ s, s / (s + ν) ∂μ = α⁻¹)
    {m : ℝ} (hm : m = 1 - α * ∫ s, (s / (s + ν)) ^ 2 ∂μ) :
    0 < m ∧ (α - 1)⁻¹ ≤ (1 - m) / m := by
  have hα0 : 0 < α := one_pos.trans hα
  have hμi := integrable_div_add_one (μ := μ) hμ
  have hlt := integral_div_add_sq_lt hμ hμi hν (he ▸ (inv_pos.2 hα0).ne')
  have hi : Integrable (fun s => (s / (s + ν)) ^ 2) μ := by
    refine Integrable.of_bound
      ((measurable_id.div (measurable_id.add_const ν)).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hμ] with s hs
    have hsν : 0 < s + ν := add_pos_of_nonneg_of_pos hs hν
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (div_nonneg hs hsν.le) ((div_le_one hsν).2 (le_add_of_nonneg_right hν.le))
  have hsq := sq_integral_le_integral_sq hi
  rw [he] at hlt hsq
  have hm0 : 0 < m := by
    have := mul_lt_mul_of_pos_left hlt hα0
    rw [mul_inv_cancel₀ hα0.ne'] at this
    linarith
  refine ⟨hm0, ?_⟩
  have h2 : α⁻¹ ≤ 1 - m := by
    have := mul_le_mul_of_nonneg_left hsq hα0.le
    rw [show α * α⁻¹ ^ 2 = α⁻¹ by field_simp] at this
    linarith
  rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.2 hα) hm0]
  have h3 : 1 ≤ α * (1 - m) := by
    have := mul_le_mul_of_nonneg_left h2 hα0.le
    rwa [mul_inv_cancel₀ hα0.ne'] at this
  linarith

/-- Rescaling the spectrum and the regularisation together leaves every functional of the filter
factor `s / (s + ν)` unchanged. -/
theorem integral_comp_div_add_map_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (f : ℝ → E) (μ : Measure ℝ) (ν : ℝ) :
    ∫ s, f (s / (s + c * ν)) ∂μ.map (c * ·) = ∫ s, f (s / (s + ν)) ∂μ := by
  have h : MeasurableEmbedding fun s : ℝ => c * s :=
    (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  rw [h.integral_map]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [← mul_add, mul_div_mul_left _ _ hc]

/-- **The ridgeless regularisation is homogeneous in the spectrum**: rescaling the spectrum by
`c > 0` multiplies the solution of `∫ s / (s + ν) ∂μ = p` by `c`. -/
theorem eq_const_mul_of_integral_div_add_map_eq [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    {c ν' p : ℝ} (hc : 0 < c) (hν : 0 < ν) (hν' : 0 < ν') (hp : p ≠ 0)
    (he : ∫ s, s / (s + ν) ∂μ = p) (he' : ∫ s, s / (s + ν') ∂μ.map (c * ·) = p) :
    ν' = c * ν := by
  have hmap : ∀ᵐ s ∂μ.map (c * ·), 0 ≤ s :=
    (ae_map_iff (measurable_const_mul c).aemeasurable measurableSet_Ici).2
      (hμ.mono fun s hs => mul_nonneg hc.le hs)
  have h : ∫ s, s / (s + c * ν) ∂μ.map (c * ·) = p :=
    (integral_comp_div_add_map_const_mul hc.ne' id μ ν).trans he
  exact (strictAntiOn_integral_div_add hmap (integrable_div_add_one hmap)
    (measure_Ioi_ne_zero_of_integral_div_add_ne_zero hmap (h ▸ hp))).injOn hν' (mul_pos hc hν)
    (he'.trans h.symm)

/-- **Lemma 12.6.1 of the Zavatone-Veth thesis**: rescale the weight spectra `μ i` by `τ i`. The
ridgeless regularisations `κ i`, solving `∫ s / (s + κ i) ∂μ i = 1 / α i`, scale with `τ i`, so
the error `ε₀ + a ∏ i, κ i / α i`, divided by `∏ i, τ i`, tends to `a ∏ i, κ i / α i` as all
`τ i → ∞`. -/
theorem tendsto_add_prod_ridgeless_div_prod_scale {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, ∀ᵐ s ∂μ i, 0 ≤ s)
    {α κ : ι → ℝ} (hα : ∀ i, 0 < α i) (hκ : ∀ i, 0 < κ i)
    (he : ∀ i, ∫ s, s / (s + κ i) ∂μ i = (α i)⁻¹) {κτ : ι → ℝ → ℝ}
    (hτ : ∀ i t, 0 < t → 0 < κτ i t ∧ ∫ s, s / (s + κτ i t) ∂(μ i).map (t * ·) = (α i)⁻¹)
    (ε₀ a : ℝ) :
    Tendsto (fun τ : ι → ℝ => (ε₀ + a * ∏ i, κτ i (τ i) / α i) / ∏ i, τ i) atTop
      (𝓝 (a * ∏ i, κ i / α i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hbig : ∀ᶠ τ : ι → ℝ in atTop, ∀ i, 1 ≤ τ i := eventually_ge_atTop (fun _ => (1 : ℝ))
  have hprod : Tendsto (fun τ : ι → ℝ => ∏ i, τ i) atTop atTop := by
    classical
    refine tendsto_atTop_mono' atTop ?_ ((Function.monotone_eval i₀).tendsto_atTop_atTop
      fun b => ⟨fun _ => b, le_rfl⟩)
    filter_upwards [hbig] with τ hτ1
    rw [Function.eval, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    exact le_mul_of_one_le_right (zero_le_one.trans (hτ1 i₀))
      (Finset.one_le_prod₀ fun i _ => hτ1 i)
  have hlim := (hprod.inv_tendsto_atTop.const_mul ε₀).add_const (a * ∏ i, κ i / α i)
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [hbig] with τ hτ1
  have hpos (i : ι) : 0 < τ i := one_pos.trans_le (hτ1 i)
  have h (i : ι) : κτ i (τ i) = τ i * κ i := by
    obtain ⟨h1, h2⟩ := hτ i (τ i) (hpos i)
    exact eq_const_mul_of_integral_div_add_map_eq (hμ i) (hpos i) (hκ i) h1
      (inv_ne_zero (hα i).ne') (he i) h2
  have hne : ∏ i, τ i ≠ 0 := (Finset.prod_pos fun i _ => hpos i).ne'
  simp only [h, mul_div_assoc, Finset.prod_mul_distrib, Pi.inv_apply]
  field_simp

/-- **The bound of Lemma 12.6.1**: each factor `κ / α` is at most `(1 - 1 / α)` times the mean of
the spectrum. -/
theorem ridgeless_div_le_one_sub_inv_mul_mean [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hi : Integrable id μ) (hν : 0 < ν) (hα : 0 < α) (he : ∫ s, s / (s + ν) ∂μ = α⁻¹) :
    ν / α ≤ (1 - α⁻¹) * ∫ s, s ∂μ := by
  have h := le_one_sub_div_mul_mean hμ hi hν (inv_pos.2 hα) he
  rw [div_le_iff₀ hα]
  refine h.trans_eq ?_
  rw [div_inv_eq_mul]
  ring

/-- **The isotropic case**: for `μ = δ₁` the solution is the positive root of
`α ν² + (α - λ - 1) ν - λ = 0`. -/
theorem ridge_selfConsistent_dirac_one_iff (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) :
    α * ν - lam = ν * ∫ s, s / (s + ν) ∂Measure.dirac 1 ↔
      ν = (lam + 1 - α + √((lam + 1 - α) ^ 2 + 4 * α * lam)) / (2 * α) := by
  have h1 : (0 : ℝ) < 1 + ν := add_pos one_pos hν
  have hq : discrim α (α - lam - 1) (-lam) =
      √((lam + 1 - α) ^ 2 + 4 * α * lam) * √((lam + 1 - α) ^ 2 + 4 * α * lam) := by
    rw [Real.mul_self_sqrt (by positivity), discrim]
    ring
  have hroot := quadratic_eq_zero_iff hα.ne' hq ν
  have hneg : ν ≠ (-(α - lam - 1) - √((lam + 1 - α) ^ 2 + 4 * α * lam)) / (2 * α) := by
    intro h
    have hle : lam + 1 - α ≤ √((lam + 1 - α) ^ 2 + 4 * α * lam) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity)))
    exact hν.not_ge (h ▸ div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [or_iff_left hneg, show -(α - lam - 1) = lam + 1 - α by ring] at hroot
  rw [integral_dirac, ← hroot, mul_one_div, eq_div_iff h1.ne', ← sub_eq_zero]
  ring_nf

end MeasureTheory
