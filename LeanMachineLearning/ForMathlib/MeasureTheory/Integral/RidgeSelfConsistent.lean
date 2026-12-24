/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The self-consistent equation of ridge regression

For a measure `μ` on `[0, ∞)` with `∫ s / (s + 1) ∂μ (s) < ∞`, the spectrum of a covariance, the
effective ridge
regularisation `ν` solves `α ν - λ = ν ∫ s / (s + ν) ∂μ (s)`, where `α` is the number of samples
per dimension and `λ` the ridge penalty. For the normalised spectrum of a `d × d` matrix `Ω` the
right-hand side is `ν / d · tr (Ω (Ω + ν)⁻¹)`. The integrability condition holds for every finite
measure and for the counting measure of the eigenvalues of a trace-class operator.

## Main results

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

private theorem norm_div_add_le {s : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν) : ‖s / (s + ν)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (div_nonneg hs (add_nonneg hs hν))]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right hν) (add_nonneg hs hν)

private theorem aestronglyMeasurable_div_add (ν : ℝ) :
    AEStronglyMeasurable (fun s => s / (s + ν)) μ :=
  (measurable_id.div (measurable_id.add_const ν)).aestronglyMeasurable

/-- A finite spectrum satisfies the integrability condition of the effective dimension. -/
theorem integrable_div_add_one [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    Integrable (fun s => s / (s + 1)) μ :=
  .of_bound (aestronglyMeasurable_div_add 1) 1
    (hμ.mono fun _ hs => norm_div_add_le hs zero_le_one)

private theorem norm_div_add_le_mul {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcν : c ≤ ν) : ‖s / (s + ν)‖ ≤ c⁻¹ * (s / (s + 1)) := by
  have hν : 0 < ν := hc.trans_le hcν
  have h1 : c * (s + 1) ≤ s + ν := by nlinarith
  rw [Real.norm_of_nonneg (div_nonneg hs (add_nonneg hs hν.le)), ← div_eq_inv_mul, div_div,
    mul_comm (s + 1)]
  exact div_le_div_of_nonneg_left hs (by positivity) h1

/-- The integrand of the effective dimension `∫ s / (s + ν) ∂μ` is integrable. -/
theorem integrable_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν) :
    Integrable (fun s => s / (s + ν)) μ :=
  (hμi.const_mul (min ν 1)⁻¹).mono' (aestronglyMeasurable_div_add ν)
    (hμ.mono fun _ hs => norm_div_add_le_mul hs (lt_min hν one_pos) (min_le_right _ _)
      (min_le_left _ _))

/-- The effective dimension `∫ s / (s + ν) ∂μ` decreases with `ν`. -/
theorem antitoneOn_integral_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) :
    AntitoneOn (fun ν => ∫ s, s / (s + ν) ∂μ) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  refine integral_mono_ae (integrable_div_add hμ hμi hb) (integrable_div_add hμ hμi ha) ?_
  filter_upwards [hμ] with s hs
  exact div_le_div_of_nonneg_left hs (add_pos_of_nonneg_of_pos hs ha) (by gcongr)

/-- The effective dimension is continuous in `ν > 0`. -/
theorem continuousOn_integral_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) :
    ContinuousOn (fun ν => ∫ s, s / (s + ν) ∂μ) (Ioi 0) := by
  intro x (hx : 0 < x)
  refine ContinuousAt.continuousWithinAt ?_
  have hc : 0 < min (x / 2) 1 := lt_min (half_pos hx) one_pos
  have hev : ∀ᶠ ν in 𝓝 x, min (x / 2) 1 ≤ ν :=
    (eventually_ge_nhds (half_lt_self hx)).mono fun ν hν => (min_le_left _ _).trans hν
  refine continuousAt_of_dominated (.of_forall fun ν => aestronglyMeasurable_div_add ν)
    (hev.mono fun ν hν => hμ.mono fun s hs => norm_div_add_le_mul hs hc (min_le_right _ _) hν)
    (hμi.const_mul _) ?_
  filter_upwards [hμ] with s hs
  exact continuousAt_const.div (by fun_prop) (add_pos_of_nonneg_of_pos hs hx).ne'

/-- The effective dimension vanishes as `ν → ∞`. -/
theorem tendsto_integral_div_add_atTop (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) :
    Tendsto (fun ν => ∫ s, s / (s + ν) ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => 1⁻¹ * (s / (s + 1)))
    (.of_forall fun ν => aestronglyMeasurable_div_add ν) ?_ (hμi.const_mul _) (.of_forall
    fun s => ?_)
  · filter_upwards [eventually_ge_atTop 1] with ν hν
    exact hμ.mono fun s hs => norm_div_add_le_mul hs one_pos le_rfl hν
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ s tendsto_id)

/-- As `ν → 0` the effective dimension tends to the mass of the positive part of the spectrum,
the rank. -/
theorem tendsto_integral_div_add_nhdsGT_zero [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    Tendsto (fun ν => ∫ s, s / (s + ν) ∂μ) (𝓝[>] 0) (𝓝 (μ.real (Ioi 0))) := by
  rw [← integral_indicator_one measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun ν => aestronglyMeasurable_div_add ν) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
    exact hμ.mono fun s hs => norm_div_add_le hs hν.le
  filter_upwards [hμ] with s hs
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have h : Tendsto (fun ν => s / (s + ν)) (𝓝 0) (𝓝 (s / (s + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by simpa using hs.ne')
  rw [add_zero, div_self hs.ne'] at h
  rw [indicator_of_mem (mem_Ioi.2 hs)]
  exact h.mono_left nhdsWithin_le_nhds

/-- A spectrum with a nonzero effective dimension charges the positive numbers. -/
theorem measure_Ioi_ne_zero_of_integral_div_add_ne_zero (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (h : ∫ s, s / (s + ν) ∂μ ≠ 0) : μ (Ioi 0) ≠ 0 := fun h0 => by
  refine h (integral_eq_zero_of_ae ?_)
  filter_upwards [hμ, measure_eq_zero_iff_ae_notMem.1 h0] with s hs hs'
  rw [le_antisymm (not_lt.1 hs') hs, zero_div, Pi.zero_apply]

/-- The second degree of freedom is at most the first. -/
theorem integral_div_add_sq_le (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν) :
    ∫ s, (s / (s + ν)) ^ 2 ∂μ ≤ ∫ s, s / (s + ν) ∂μ := by
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_div_add hμ hμi hν) ?_
  filter_upwards [hμ] with s hs
  exact pow_le_of_le_one (div_nonneg hs (add_nonneg hs hν.le))
    (div_le_one_of_le₀ (le_add_of_nonneg_right hν.le) (add_nonneg hs hν.le)) two_ne_zero

/-- The first degree of freedom is at most the rank. -/
theorem integral_div_add_le_measureReal_Ioi [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hν : 0 < ν) : ∫ s, s / (s + ν) ∂μ ≤ μ.real (Ioi 0) := by
  rw [← integral_indicator_one measurableSet_Ioi]
  refine integral_mono_ae (integrable_div_add hμ (integrable_div_add_one hμ) hν)
    ((integrable_const 1).indicator measurableSet_Ioi) ?_
  filter_upwards [hμ] with s hs
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · rw [indicator_of_mem (mem_Ioi.2 hs)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hν.le) (add_nonneg hs.le hν.le)

/-- The equation in the form `α - λ / ν = ∫ s / (s + ν) ∂μ`. -/
private theorem ridge_iff (hν : 0 < ν) (I : ℝ) :
    α * ν - lam = ν * I ↔ α - lam / ν - I = 0 := by
  have h : α - lam / ν - I = (α * ν - lam - ν * I) / ν := by
    field_simp
  rw [h, div_eq_zero_iff, or_iff_left hν.ne', sub_eq_zero]

/-- The function `ν ↦ α - λ / ν - ∫ s / (s + ν) ∂μ` increases strictly. -/
private theorem strictMonoOn_ridge (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hlam : 0 < lam) :
    StrictMonoOn (fun ν => α - lam / ν - ∫ s, s / (s + ν) ∂μ) (Ioi 0) :=
by
  intro a ha b hb hab
  have h1 := div_lt_div_of_pos_left hlam ha hab
  have h2 := antitoneOn_integral_div_add hμ hμi ha hb hab.le
  dsimp only at h2 ⊢
  linarith

/-- **The self-consistent equation of ridge regression has exactly one positive solution.** No
moment of the spectrum is needed. -/
theorem existsUnique_ridge_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hα : 0 < α) (hlam : 0 < lam) :
    ∃! ν, 0 < ν ∧ α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ := by
  have ha : 0 < lam / α := div_pos hlam hα
  obtain ⟨b, hb, hIb⟩ : ∃ b, max (lam / α) (2 * lam / α) ≤ b ∧ ∫ s, s / (s + b) ∂μ ≤ α / 2 :=
    ((eventually_ge_atTop _).and
      ((tendsto_integral_div_add_atTop hμ hμi).eventually_le_const (half_pos hα))).exists
  have hb0 : 0 < b := ha.trans_le ((le_max_left _ _).trans hb)
  have hFa : α - lam / (lam / α) - ∫ s, s / (s + lam / α) ∂μ ≤ 0 := by
    rw [div_div_cancel₀ hlam.ne', sub_self, zero_sub, neg_nonpos]
    exact integral_nonneg_of_ae (hμ.mono fun s hs => div_nonneg hs (add_nonneg hs ha.le))
  have hFb : 0 ≤ α - lam / b - ∫ s, s / (s + b) ∂μ := by
    have h : lam / b ≤ α / 2 := by
      have := (div_le_iff₀ hα).1 ((le_max_right _ _).trans hb)
      rw [div_le_iff₀ hb0]
      linarith
    linarith
  have hsub : Icc (lam / α) b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  have hc : ContinuousOn (fun ν => α - lam / ν - ∫ s, s / (s + ν) ∂μ) (Icc (lam / α) b) :=
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun x hx => (hsub hx).ne')).sub ((continuousOn_integral_div_add hμ hμi).mono hsub)
  obtain ⟨ν, hν, h0⟩ := intermediate_value_Icc ((le_max_left _ _).trans hb) hc ⟨hFa, hFb⟩
  refine ⟨ν, ⟨hsub hν, (ridge_iff (hsub hν) _).2 h0⟩, fun y ⟨hy, he⟩ => ?_⟩
  exact (strictMonoOn_ridge hμ hμi hlam).injOn hy (hsub hν) (((ridge_iff hy _).1 he).trans h0.symm)

/-- **The effective regularisation increases with the penalty.** -/
theorem ridge_selfConsistent_lt_of_lt_penalty (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) {lam' ν' : ℝ} (hlam : 0 < lam) (h : lam < lam')
      (hν : 0 < ν) (hν' : 0 < ν')
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ)
    (he' : α * ν' - lam' = ν' * ∫ s, s / (s + ν') ∂μ) : ν < ν' := by
  refine ((strictMonoOn_ridge (α := α) hμ hμi (hlam.trans h)).lt_iff_lt hν hν').1 ?_
  rw [(ridge_iff hν' _).1 he', ← (ridge_iff hν _).1 he]
  gcongr

/-- **The effective regularisation decreases with the number of samples.** -/
theorem ridge_selfConsistent_lt_of_lt_sampleRatio (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) {α' ν' : ℝ} (hlam : 0 < lam) (h : α < α')
      (hν : 0 < ν) (hν' : 0 < ν')
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ)
    (he' : α' * ν' - lam = ν' * ∫ s, s / (s + ν') ∂μ) : ν' < ν := by
  refine ((strictMonoOn_ridge (α := α') hμ hμi hlam).lt_iff_lt hν' hν).1 ?_
  rw [(ridge_iff hν' _).1 he', ← (ridge_iff hν _).1 he]
  gcongr

/-- **The effective regularisation is at least `λ / α`.** -/
theorem div_le_ridge_selfConsistent (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hα : 0 < α) (hν : 0 < ν)
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ) : lam / α ≤ ν := by
  have h0 : 0 ≤ ν * ∫ s, s / (s + ν) ∂μ := mul_nonneg hν.le
    (integral_nonneg_of_ae (hμ.mono fun s hs => div_nonneg hs (add_nonneg hs hν.le)))
  rw [div_le_iff₀ hα]
  linarith

/-- **The effective regularisation is at most `(λ + ∫ s ∂μ) / α`.** -/
theorem ridge_selfConsistent_le (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hi : Integrable id μ) (hα : 0 < α) (hν : 0 < ν)
    (he : α * ν - lam = ν * ∫ s, s / (s + ν) ∂μ) : ν ≤ (lam + ∫ s, s ∂μ) / α := by
  have h1 : ν * ∫ s, s / (s + ν) ∂μ ≤ ∫ s, s ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_div_add hμ hμi hν).const_mul ν) hi ?_
    filter_upwards [hμ] with s hs
    rw [← mul_div_assoc, div_le_iff₀ (add_pos_of_nonneg_of_pos hs hν), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) hs
  rw [le_div_iff₀ hα]
  linarith

/-- **The denominator of the asymptotic bias and variance is positive**:
`α - ∫ (s / (s + ν))² ∂μ ≥ λ / ν`. -/
theorem div_le_sub_integral_div_add_sq (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hν : 0 < ν) (he : α * ν - lam = ν * ∫ s, s /
      (s + ν) ∂μ) :
    lam / ν ≤ α - ∫ s, (s / (s + ν)) ^ 2 ∂μ := by
  have h := integral_div_add_sq_le hμ hμi hν
  have h0 := (ridge_iff hν _).1 he
  linarith

/-- The effective dimension decreases strictly when the spectrum is not zero. -/
theorem strictAntiOn_integral_div_add (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) (hpos : μ (Ioi 0) ≠ 0) : StrictAntiOn
      (fun ν => ∫ s, s / (s + ν) ∂μ) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hle : ∀ᵐ s ∂μ, s / (s + b) ≤ s / (s + a) := hμ.mono fun s hs =>
    div_le_div_of_nonneg_left hs (add_pos_of_nonneg_of_pos hs ha) (by gcongr)
  refine (antitoneOn_integral_div_add hμ hμi ha hb hab.le).lt_of_ne fun h => hpos ?_
  have hae := (integral_eq_iff_of_ae_le (integrable_div_add hμ hμi hb)
    (integrable_div_add hμ hμi ha) hle).1 h
  refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun s hs (h0 : 0 < s) => ?_)
  exact (div_lt_div_of_pos_left h0 (add_pos h0 ha) (by gcongr)).ne hs

/-- Without penalty and with at least as many samples as the rank, there is no positive
solution. -/
theorem integral_div_add_ne_of_le [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hα : 0 < α)
    (hrank : μ.real (Ioi 0) ≤ α) (hν : 0 < ν) : ∫ s, s / (s + ν) ∂μ < α := by
  by_cases hpos : μ (Ioi 0) = 0
  · refine lt_of_le_of_lt (integral_div_add_le_measureReal_Ioi hμ hν) ?_
    simpa [measureReal_def, hpos] using hα
  have h2 : ν / 2 ∈ Ioi (0 : ℝ) := half_pos hν
  exact (strictAntiOn_integral_div_add hμ (integrable_div_add_one hμ) hpos h2 hν
    (half_lt_self hν)).trans_le
    ((integral_div_add_le_measureReal_Ioi hμ h2.out).trans hrank)

/-- **The ridgeless equation**: with fewer samples than the rank, `∫ s / (s + ν) ∂μ = α` has
exactly one positive solution. -/
theorem existsUnique_ridgeless [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hα : 0 < α)
    (hrank : α < μ.real (Ioi 0)) : ∃! ν, 0 < ν ∧ ∫ s, s / (s + ν) ∂μ = α := by
  have hpos : μ (Ioi 0) ≠ 0 := fun h => by
    rw [measureReal_def, h] at hrank
    exact (hα.trans hrank).false
  obtain ⟨a, hIa, ha⟩ : ∃ a, α < ∫ s, s / (s + a) ∂μ ∧ 0 < a :=
    (((tendsto_integral_div_add_nhdsGT_zero hμ).eventually_const_lt hrank).and
      self_mem_nhdsWithin).exists
  obtain ⟨b, hIb, hab⟩ : ∃ b, ∫ s, s / (s + b) ∂μ < α ∧ a ≤ b :=
    (((tendsto_integral_div_add_atTop hμ (integrable_div_add_one hμ)).eventually_lt_const hα).and
      (eventually_ge_atTop a)).exists
  obtain ⟨ν, hν, h⟩ := intermediate_value_Icc' hab
    ((continuousOn_integral_div_add hμ (integrable_div_add_one hμ)).mono
      fun x hx => ha.trans_le hx.1) ⟨hIb.le, hIa.le⟩
  have hν0 : 0 < ν := ha.trans_le hν.1
  exact ⟨ν, ⟨hν0, h⟩, fun y ⟨hy, he⟩ =>
    (strictAntiOn_integral_div_add hμ (integrable_div_add_one hμ) hpos).injOn hy hν0
      (he.trans h.symm)⟩

/-- **The ridgeless limit**: let `ν₀ ≥ 0` be such that the effective dimension is below `α`
after `ν₀`, and equal to `α` at `ν₀` if `ν₀ > 0`. Then the solutions for the penalty `λ` tend to
`ν₀` as `λ → 0`. -/
theorem tendsto_ridge_selfConsistent_nhdsGT_zero (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    (hμi : Integrable (fun s => s / (s + 1)) μ) {ν₀ : ℝ} (h0 : 0 ≤ ν₀)
      (hlt : ∀ ν, ν₀ < ν → ∫ s, s / (s + ν) ∂μ < α)
    (heq : 0 < ν₀ → ∫ s, s / (s + ν₀) ∂μ = α) {ν : ℝ → ℝ} (hν : ∀ lam, 0 < lam → 0 < ν lam)
    (he : ∀ lam, 0 < lam → α * ν lam - lam = ν lam * ∫ s, s / (s + ν lam) ∂μ) :
    Tendsto ν (𝓝[>] 0) (𝓝 ν₀) := by
  have hlow (lam : ℝ) (hlam : 0 < lam) : ν₀ < ν lam := by
    rcases h0.eq_or_lt with h | h
    · exact h ▸ hν lam hlam
    refine ((strictMonoOn_ridge (α := α) hμ hμi hlam).lt_iff_lt h (hν lam hlam)).1 ?_
    rw [(ridge_iff (hν lam hlam) _).1 (he lam hlam), heq h, sub_right_comm, sub_self, zero_sub,
      neg_lt_zero]
    exact div_pos hlam h
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact ha.trans (hlow lam hlam)
  have hb0 : 0 < b := h0.trans_lt hb
  have hgap : 0 < b * (α - ∫ s, s / (s + b) ∂μ) := mul_pos hb0 (sub_pos.2 (hlt b hb))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hgap)]
    with lam (hlam : 0 < lam) (hsmall : lam < _)
  refine ((strictMonoOn_ridge (α := α) hμ hμi hlam).lt_iff_lt (hν lam hlam) hb0).1 ?_
  rw [(ridge_iff (hν lam hlam) _).1 (he lam hlam), sub_right_comm, sub_pos, div_lt_iff₀ hb0,
    mul_comm]
  exact hsmall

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
