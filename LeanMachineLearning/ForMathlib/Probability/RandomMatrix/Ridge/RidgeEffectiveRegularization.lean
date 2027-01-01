/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.PowerLawSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# The effective regularization of ridge regression

Ridge regression with `n` samples, ridge parameter `lam` and feature covariance with eigenvalues
`ξ k ≥ 0` behaves like a regression with infinitely many samples and another ridge parameter
`κ = κ(n, lam)`, the *effective regularization*. It solves

  `∑ k, ξ k / (ξ k + κ) + lam / κ = n`.

The sum is called the degrees of freedom at `κ`. This file proves existence, uniqueness,
monotonicity, continuity and bounds for `κ`, and its order for eigenvalues comparable to `k ^ (-a)`.

## Setting

The spectrum is a function `ξ ≥ 0` on a measure space `(α, μ)`, and the only standing hypothesis is
that `ξ / (ξ + 1)` is integrable. With the counting measure this is a summable family of
eigenvalues, hence a positive trace-class operator; with a finite measure `μ` it is every
measurable `ξ ≥ 0`, in particular the limiting spectral measures of random matrix theory. The
number of samples `n > 0` is real.

## Main definitions

* `MeasureTheory.effectiveRegularization μ ξ n lam`: the least `ν` with
  `∫ ξ / (ξ + ν) dμ + lam / ν ≤ n`. This formula also makes sense at `lam = 0`, where it gives the
  ridgeless limit.

## Main results

* `MeasureTheory.tendsto_ofReal_integral_div_add_nhdsGT_zero`: the degrees of freedom tend to the
  number of nonzero eigenvalues as the regularization tends to `0`.
* `MeasureTheory.integral_div_add_add_div_eq_iff`: a number `ν > 0` solves the equation exactly when
  it is the effective regularization.
* `MeasureTheory.effectiveRegularization_pos_iff`,
  `MeasureTheory.existsUnique_integral_div_add_add_div_eq`: there is a positive solution exactly
  when `lam > 0` or `n` is less than the number of nonzero eigenvalues.
  `MeasureTheory.existsUnique_tsum_div_add_add_div_eq` is the case of a summable family.
* `MeasureTheory.effectiveRegularization_mono`,
  `MeasureTheory.effectiveRegularization_strictMonoOn`,
  `MeasureTheory.monotoneOn_div_effectiveRegularization`: monotonicity.
* `MeasureTheory.continuousOn_effectiveRegularization`: joint continuity for `n > 0` and `lam ≥ 0`;
  `MeasureTheory.tendsto_effectiveRegularization_nhdsGT_zero` is the ridgeless limit.
* `MeasureTheory.div_le_effectiveRegularization`, `MeasureTheory.effectiveRegularization_le_div`,
  `MeasureTheory.mul_sub_one_le_effectiveRegularization`: bounds for a general spectrum.
* `MeasureTheory.div_effectiveRegularization_le_sub_integral_sq`: the second degrees of freedom are
  at most `n - lam / κ`.
* `MeasureTheory.effectiveRegularization_count_mem_Icc`: if `ξ k` is comparable to `(k + 1) ^ (-a)`,
  `a > 1`, then `κ` is comparable to `lam / n + n ^ (-a)`. The upper bound uses only the upper bound
  on `ξ`, and the lower bound uses only a lower bound on the first `2 n` eigenvalues.
* `Matrix.IsHermitian.trace_mul_inv_add_smul_one`: the degrees of freedom of a Hermitian matrix `A`
  are `tr (A (A + ν)⁻¹)`.
* `Matrix.IsHermitian.trace_mul_inv_add_smul_one_pow`: the traces of the powers of `A (A + ν)⁻¹`.

With `m = 1 / κ` the equation is the Silverstein equation of the Marchenko–Pastur law at the real
point `-lam / n`. The file `TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein` studies
that equation in the upper half-plane, where it does not give the statements above.

## References

* C. Cheng, A. Montanari, *Dimension free ridge regression*, arXiv:2210.08571.
* T. Misiakiewicz, B. Saeed, *A non-asymptotic theory of kernel ridge regression: deterministic
  equivalents, test error, and GCV estimator*, arXiv:2403.08938.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ξ : α → ℝ} {n lam ν : ℝ}

/-! ### The degrees of freedom `ν ↦ ∫ ξ / (ξ + ν) dμ` -/

/-- If `ξ ≥ 0` and `ξ / (ξ + 1)` is integrable, then `ξ` is measurable. -/
theorem aemeasurable_of_integrable_div_add_one (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) : AEMeasurable ξ μ := by
  have h := hint.aemeasurable
  refine (h.div (aemeasurable_const.sub h : AEMeasurable (fun x => 1 - ξ x / (ξ x + 1)) μ)).congr ?_
  filter_upwards [hξ] with x hx
  have hx' : 0 ≤ ξ x := hx
  have h1 : 1 - ξ x / (ξ x + 1) = (ξ x + 1)⁻¹ := by field_simp; ring
  simp only [Pi.div_apply, Pi.sub_apply, h1]
  field_simp

/-- If `ξ ≥ 0` and `ξ / (ξ + 1)` is integrable, then so is `ξ / (ξ + ν)` for every `ν > 0`. -/
theorem integrable_div_add_of_pos (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hν : 0 < ν) :
    Integrable (fun x => ξ x / (ξ x + ν)) μ := by
  have hm := aemeasurable_of_integrable_div_add_one hξ hint
  refine (hint.const_mul (1 + ν⁻¹)).mono' (hm.div (hm.add_const ν)).aestronglyMeasurable ?_
  filter_upwards [hξ] with x hx
  have hx' : 0 ≤ ξ x := hx
  rw [Real.norm_of_nonneg (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h2 : (1 + ν⁻¹) * ξ x * (ξ x + ν) = ξ x * (ξ x + 1) + ξ x * (ν + ν⁻¹ * ξ x) := by
    field_simp; ring
  rw [h2]
  have : 0 ≤ ξ x * (ν + ν⁻¹ * ξ x) := by positivity
  linarith

/-- For an integrable `ξ ≥ 0`, for example the eigenvalues of a trace-class operator, the function
`ξ / (ξ + ν)`, `ν > 0`, is integrable. -/
theorem Integrable.div_add_const (hint : Integrable ξ μ) (hξ : 0 ≤ᵐ[μ] ξ) (hν : 0 < ν) :
    Integrable (fun x => ξ x / (ξ x + ν)) μ := by
  have hm := hint.aemeasurable
  refine (hint.div_const ν).mono' (hm.div (hm.add_const ν)).aestronglyMeasurable ?_
  filter_upwards [hξ] with x hx
  have hx' : 0 ≤ ξ x := hx
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith

/-- For a finite measure, `ξ / (ξ + ν)` is integrable for every measurable `ξ ≥ 0`. -/
theorem integrable_div_add_of_isFiniteMeasure [IsFiniteMeasure μ] (hm : AEMeasurable ξ μ)
    (hξ : 0 ≤ᵐ[μ] ξ) (hν : 0 < ν) : Integrable (fun x => ξ x / (ξ x + ν)) μ := by
  refine .of_bound (hm.div (hm.add_const ν)).aestronglyMeasurable 1 ?_
  filter_upwards [hξ] with x hx
  have hx' : 0 ≤ ξ x := hx
  rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

/-- The degrees of freedom are nonnegative. -/
theorem integral_div_add_nonneg (hξ : 0 ≤ᵐ[μ] ξ) (hν : 0 < ν) :
    0 ≤ ∫ x, ξ x / (ξ x + ν) ∂μ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hξ] with x hx
  have hx' : 0 ≤ ξ x := hx
  exact div_nonneg hx' (by positivity)

/-- The degrees of freedom increase with the spectrum and decrease with the regularization. -/
theorem integral_div_add_le_integral_div_add {ξ' : α → ℝ} {ν' : ℝ} (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ' x / (ξ' x + 1)) μ) (hle : ξ ≤ᵐ[μ] ξ') (hν' : 0 < ν')
    (hνν' : ν' ≤ ν) :
    ∫ x, ξ x / (ξ x + ν) ∂μ ≤ ∫ x, ξ' x / (ξ' x + ν') ∂μ := by
  have hν : 0 < ν := hν'.trans_le hνν'
  refine integral_mono_of_nonneg ?_ (integrable_div_add_of_pos (hξ.trans hle) hint hν') ?_
  · filter_upwards [hξ] with x hx
    have hx' : 0 ≤ ξ x := hx
    exact div_nonneg hx' (by positivity)
  · filter_upwards [hξ, hle] with x hx hx'
    have h0 : 0 ≤ ξ x := hx
    have h1 : 0 ≤ ξ' x := h0.trans hx'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hx' hνν' hν'.le h1]

/-- The degrees of freedom decrease strictly with the regularization where they do not vanish. -/
theorem integral_div_add_lt_integral_div_add {ν' : ℝ} (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hν' : 0 < ν') (hνν' : ν' < ν)
    (h0 : ∫ x, ξ x / (ξ x + ν) ∂μ ≠ 0) :
    ∫ x, ξ x / (ξ x + ν) ∂μ < ∫ x, ξ x / (ξ x + ν') ∂μ := by
  have hν : 0 < ν := hν'.trans hνν'
  refine lt_of_le_of_ne (integral_div_add_le_integral_div_add hξ hint (EventuallyLE.refl _ _)
    hν' hνν'.le) fun heq => h0 ?_
  have hsub : ∫ x, (ξ x / (ξ x + ν') - ξ x / (ξ x + ν)) ∂μ = 0 := by
    rw [integral_sub (integrable_div_add_of_pos hξ hint hν')
      (integrable_div_add_of_pos hξ hint hν), heq, sub_self]
  have hdiff : ∀ x, 0 ≤ ξ x → ξ x / (ξ x + ν') - ξ x / (ξ x + ν) =
      ξ x * (ν - ν') / ((ξ x + ν') * (ξ x + ν)) := fun x hx => by
    have h1 : ξ x + ν' ≠ 0 := by positivity
    have h2 : ξ x + ν ≠ 0 := by positivity
    field_simp; ring
  rw [integral_eq_zero_iff_of_nonneg_ae (f := fun x => ξ x / (ξ x + ν') - ξ x / (ξ x + ν)) ?_
    ((integrable_div_add_of_pos hξ hint hν').sub (integrable_div_add_of_pos hξ hint hν))] at hsub
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [hξ, hsub] with x hx hx'
    have hx0 : 0 ≤ ξ x := hx
    have h3 : ξ x * (ν - ν') / ((ξ x + ν') * (ξ x + ν)) = 0 := (hdiff x hx0).symm.trans hx'
    have h4 : (ξ x + ν') * (ξ x + ν) ≠ 0 := by positivity
    have h5 : ξ x = 0 := by
      simpa [h4, (sub_pos.2 hνν').ne'] using h3
    simp [h5]
  · filter_upwards [hξ] with x hx
    have hx0 : 0 ≤ ξ x := hx
    have : 0 ≤ ν - ν' := by linarith
    change 0 ≤ ξ x / (ξ x + ν') - ξ x / (ξ x + ν)
    rw [hdiff x hx0]
    positivity

/-- The degrees of freedom are continuous in the regularization. -/
theorem continuousAt_integral_div_add (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hν : 0 < ν) :
    ContinuousAt (fun ν => ∫ x, ξ x / (ξ x + ν) ∂μ) ν := by
  have hm := aemeasurable_of_integrable_div_add_one hξ hint
  refine continuousAt_of_dominated (bound := fun x => ξ x / (ξ x + ν / 2))
    (Eventually.of_forall fun t => (hm.div (hm.add_const t)).aestronglyMeasurable) ?_
    (integrable_div_add_of_pos hξ hint (half_pos hν)) ?_
  · filter_upwards [lt_mem_nhds (half_lt_self hν)] with t ht
    filter_upwards [hξ] with x hx
    have hx' : 0 ≤ ξ x := hx
    have ht0 : 0 < t := (half_pos hν).trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  · filter_upwards [hξ] with x hx
    have hx' : 0 ≤ ξ x := hx
    have : ξ x + ν ≠ 0 := by positivity
    fun_prop (disch := assumption)

/-- The degrees of freedom vanish as the regularization tends to infinity. -/
theorem tendsto_integral_div_add_atTop_of_integrable (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) :
    Tendsto (fun ν => ∫ x, ξ x / (ξ x + ν) ∂μ) atTop (𝓝 0) := by
  have hm := aemeasurable_of_integrable_div_add_one hξ hint
  rw [← integral_zero α ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ξ x / (ξ x + 1))
    (Eventually.of_forall fun t => (hm.div (hm.add_const t)).aestronglyMeasurable) ?_ hint ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    filter_upwards [hξ] with x hx
    have hx' : 0 ≤ ξ x := hx
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  · exact Eventually.of_forall fun x =>
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)

private theorem lintegral_indicator_support (hm : AEMeasurable ξ μ) :
    ∫⁻ x, (Function.support ξ).indicator 1 x ∂μ = μ (Function.support ξ) :=
  lintegral_indicator_one₀ (hm.nullMeasurable (measurableSet_singleton 0).compl)

/-- The degrees of freedom are at most the measure of the support of `ξ`. -/
theorem ofReal_integral_div_add_le (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hν : 0 ≤ ν) :
    ENNReal.ofReal (∫ x, ξ x / (ξ x + ν) ∂μ) ≤ μ (Function.support ξ) := by
  by_cases hi : Integrable (fun x => ξ x / (ξ x + ν)) μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi
        (by filter_upwards [hξ] with x hx using div_nonneg hx (add_nonneg hx hν)),
      ← lintegral_indicator_support (aemeasurable_of_integrable_div_add_one hξ hint)]
    refine lintegral_mono_ae ?_
    filter_upwards [hξ] with x hx
    have hx' : 0 ≤ ξ x := hx
    by_cases h0 : ξ x = 0
    · simp [h0]
    · rw [indicator_of_mem h0, Pi.one_apply, ENNReal.ofReal_le_one]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right hν) (add_nonneg hx' hν)
  · simp [integral_undef hi]

/-- The degrees of freedom are positive exactly when `ξ` does not vanish almost everywhere. -/
theorem integral_div_add_pos_iff (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hν : 0 < ν) :
    0 < ∫ x, ξ x / (ξ x + ν) ∂μ ↔ 0 < μ (Function.support ξ) := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [hξ] with x hx using div_nonneg hx (add_nonneg hx hν.le))
    (integrable_div_add_of_pos hξ hint hν)]
  refine iff_of_eq (congrArg (0 < ·) (measure_congr ?_))
  filter_upwards [hξ] with x hx
  have hx' : ξ x + ν ≠ 0 := (add_pos_of_nonneg_of_pos hx hν).ne'
  simp [hx']

/-- The second degrees of freedom `∫ (ξ / (ξ + ν)) ^ 2 dμ` are at most the first. -/
theorem integral_sq_div_add_le (hξ : 0 ≤ᵐ[μ] ξ) (hν : 0 ≤ ν)
    (hint : Integrable (fun x => ξ x / (ξ x + ν)) μ) :
    ∫ x, (ξ x / (ξ x + ν)) ^ 2 ∂μ ≤ ∫ x, ξ x / (ξ x + ν) ∂μ := by
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hint ?_
  filter_upwards [hξ] with x hx
  exact pow_le_of_le_one (div_nonneg hx (add_nonneg hx hν))
    (div_le_one_of_le₀ (le_add_of_nonneg_right hν) (add_nonneg hx hν)) two_ne_zero

/-- As the regularization tends to zero, the degrees of freedom exceed every number below the
measure of the support of `ξ`, which may be infinite. -/
theorem exists_lt_integral_div_add (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ)
    (hn : ENNReal.ofReal n < μ (Function.support ξ)) :
    ∃ ν > 0, n < ∫ x, ξ x / (ξ x + ν) ∂μ := by
  have hm := aemeasurable_of_integrable_div_add_one hξ hint
  have hlim : Tendsto (fun k : ℕ => ∫⁻ x, ENNReal.ofReal (ξ x / (ξ x + 1 / ((k : ℝ) + 1))) ∂μ) atTop
      (𝓝 (∫⁻ x, (Function.support ξ).indicator 1 x ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun k => (hm.div (hm.add_const _)).ennreal_ofReal) ?_ ?_
    · filter_upwards [hξ] with x hx k l hkl
      have hx' : 0 ≤ ξ x := hx
      dsimp only
      gcongr
    · filter_upwards [hξ] with x hx
      have hx' : 0 ≤ ξ x := hx
      by_cases h0 : ξ x = 0
      · simp [h0]
      · have h1 : Tendsto (fun k : ℕ => ξ x / (ξ x + 1 / ((k : ℝ) + 1))) atTop
            (𝓝 (ξ x / (ξ x + 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
            (by simpa using h0)
        rw [add_zero, div_self h0] at h1
        simpa [h0] using ENNReal.tendsto_ofReal h1
  rw [lintegral_indicator_support hm] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds hn)).exists
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_div_add_of_pos hξ hint hpos)
    (by filter_upwards [hξ] with x hx using div_nonneg hx (add_nonneg hx hpos.le))] at hk
  exact ⟨_, hpos, lt_of_not_ge fun h => hk.not_ge (ENNReal.ofReal_le_ofReal h)⟩

/-- **The degrees of freedom at regularization zero.** As `ν` decreases to `0`, the degrees of
freedom tend to the measure of the support of `ξ`, which may be infinite. -/
theorem tendsto_ofReal_integral_div_add_nhdsGT_zero (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) :
    Tendsto (fun ν => ENNReal.ofReal (∫ x, ξ x / (ξ x + ν) ∂μ)) (𝓝[>] 0)
      (𝓝 (μ (Function.support ξ))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hle : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha.ne_top
    obtain ⟨ν₀, hν₀, hlt⟩ := exists_lt_integral_div_add hξ hint (hle.symm ▸ ha)
    filter_upwards [Ioo_mem_nhdsGT hν₀] with ν hν
    rw [← hle]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
      (hlt.trans_le (integral_div_add_le_integral_div_add hξ hint (EventuallyLE.refl _ _) hν.1
        hν.2.le))
  · filter_upwards [self_mem_nhdsWithin] with ν hν
    exact (ofReal_integral_div_add_le hξ hint (le_of_lt hν)).trans_lt ha

/-- The case of `tendsto_ofReal_integral_div_add_nhdsGT_zero` with finitely many nonzero
eigenvalues, as a limit of real numbers. -/
theorem tendsto_integral_div_add_nhdsGT_zero_of_support (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hfin : μ (Function.support ξ) ≠ ∞) :
    Tendsto (fun ν => ∫ x, ξ x / (ξ x + ν) ∂μ) (𝓝[>] 0) (𝓝 (μ.real (Function.support ξ))) := by
  refine ((ENNReal.tendsto_toReal hfin).comp
    (tendsto_ofReal_integral_div_add_nhdsGT_zero hξ hint)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact ENNReal.toReal_ofReal (integral_div_add_nonneg hξ hν)

/-! ### The effective regularization -/

/-- **The effective regularization** `κ = κ(n, lam)` of ridge regression with `n` samples, ridge
parameter `lam` and population spectrum `ξ`, where the eigenvalues are counted by the measure `μ`:
the least `ν` with `∫ ξ / (ξ + ν) dμ + lam / ν ≤ n`. For `lam > 0` it is the unique positive
solution of `n = ∫ ξ / (ξ + κ) dμ + lam / κ`. For `lam = 0` this holds if `n` is less than the
measure of the support of `ξ`, and otherwise `κ = 0`. -/
noncomputable def effectiveRegularization (μ : Measure α) (ξ : α → ℝ) (n lam : ℝ) : ℝ :=
  sInf {ν | 0 < ν ∧ ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν ≤ n}

theorem effectiveRegularization_def (μ : Measure α) (ξ : α → ℝ) (n lam : ℝ) :
    effectiveRegularization μ ξ n lam =
      sInf {ν | 0 < ν ∧ ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν ≤ n} :=
  (rfl)

/-- The effective regularization is nonnegative. -/
theorem effectiveRegularization_nonneg (μ : Measure α) (ξ : α → ℝ) (n lam : ℝ) :
    0 ≤ effectiveRegularization μ ξ n lam :=
  Real.sInf_nonneg fun _ h => h.1.le

private theorem bddBelow_effectiveRegularization_set :
    BddBelow {ν | 0 < ν ∧ ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν ≤ n} :=
  ⟨0, fun _ h => h.1.le⟩

private theorem continuousAt_integral_div_add_add_div (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hν : 0 < ν) :
    ContinuousAt (fun ν => ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν) ν :=
  (continuousAt_integral_div_add hξ hint hν).add (continuousAt_const.div continuousAt_id hν.ne')

private theorem effectiveRegularization_set_nonempty (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) :
    {ν | 0 < ν ∧ ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν ≤ n}.Nonempty := by
  have h : Tendsto (fun ν => ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν) atTop (𝓝 0) := by
    simpa using (tendsto_integral_div_add_atTop_of_integrable hξ hint).add
      (tendsto_const_nhds (x := lam) |>.div_atTop tendsto_id)
  obtain ⟨ν, h1, h2⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hn))).exists
  exact ⟨ν, h1, h2.le⟩

/-- **Characterization of the effective regularization by a strict inequality:** for `ν > 0`,
`κ < ν` exactly when `∫ ξ / (ξ + ν) dμ + lam / ν < n`. -/
theorem effectiveRegularization_lt_iff (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam) (hν : 0 < ν) :
    effectiveRegularization μ ξ n lam < ν ↔ ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν < n := by
  constructor
  · intro h
    obtain ⟨ν', ⟨hν', hle⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (effectiveRegularization_set_nonempty hξ hint hn) h
    have hdiv : lam / ν ≤ lam / ν' := by gcongr
    by_cases h0 : ∫ x, ξ x / (ξ x + ν) ∂μ = 0
    · rcases hlam.eq_or_lt with rfl | hlam
      · simpa [h0] using hn
      · have h1 : lam / ν < lam / ν' := by gcongr
        have h2 := integral_div_add_nonneg hξ hν'
        linarith
    · linarith [integral_div_add_lt_integral_div_add hξ hint hν' hlt h0]
  · intro h
    have hev := (continuousAt_integral_div_add_add_div (lam := lam) hξ hint hν).eventually
      (gt_mem_nhds h)
    obtain ⟨ν', hν', h0⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := Iio ν))).and (Ioo_mem_nhdsLT hν)).exists
    exact (csInf_le bddBelow_effectiveRegularization_set ⟨h0.1, hν'.le⟩).trans_lt h0.2

/-- **Characterization of the effective regularization by an inequality:** for `ν > 0`, `κ ≤ ν`
exactly when `∫ ξ / (ξ + ν) dμ + lam / ν ≤ n`. -/
theorem effectiveRegularization_le_iff (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam) (hν : 0 < ν) :
    effectiveRegularization μ ξ n lam ≤ ν ↔ ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν ≤ n := by
  refine ⟨fun h => ?_, fun h => csInf_le bddBelow_effectiveRegularization_set ⟨hν, h⟩⟩
  have hcont := (continuousAt_integral_div_add_add_div (lam := lam) hξ hint hν).tendsto
  refine le_of_tendsto (hcont.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] ν) _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((effectiveRegularization_lt_iff hξ hint hn hlam (hν.trans ht)).1 (h.trans_lt ht)).le

/-- **The equation of the effective regularization, and uniqueness.** For `ν > 0`, the equation
`∫ ξ / (ξ + ν) dμ + lam / ν = n` holds exactly when `ν` is the effective regularization. -/
theorem integral_div_add_add_div_eq_iff (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam) (hν : 0 < ν) :
    ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν = n ↔ effectiveRegularization μ ξ n lam = ν := by
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, effectiveRegularization_lt_iff hξ hint hn hlam hν,
    effectiveRegularization_le_iff hξ hint hn hlam hν]

/-- The effective regularization is positive exactly when `lam > 0` or `n` is less than the measure
of the support of `ξ`, which is the number of nonzero eigenvalues. -/
theorem effectiveRegularization_pos_iff (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam) :
    0 < effectiveRegularization μ ξ n lam ↔
      0 < lam ∨ ENNReal.ofReal n < μ (Function.support ξ) := by
  constructor
  · intro h
    by_contra! hcon
    obtain rfl : lam = 0 := le_antisymm hcon.1 hlam
    have h2 : 0 < effectiveRegularization μ ξ n 0 / 2 := half_pos h
    refine (half_lt_self h).not_ge ((effectiveRegularization_le_iff hξ hint hn le_rfl h2).2 ?_)
    rw [zero_div, add_zero]
    exact (ENNReal.ofReal_le_ofReal_iff hn.le).1
      ((ofReal_integral_div_add_le hξ hint h2.le).trans hcon.2)
  · intro h
    obtain ⟨ν, hν, hlt⟩ : ∃ ν > 0, n < ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν := by
      rcases h with h | h
      · refine ⟨lam / (n + 1), by positivity, ?_⟩
        have h1 := integral_div_add_nonneg hξ (by positivity : 0 < lam / (n + 1))
        rw [div_div_cancel₀ h.ne']
        linarith
      · obtain ⟨ν, hν, hlt⟩ := exists_lt_integral_div_add hξ hint h
        exact ⟨ν, hν, by linarith [div_nonneg hlam (le_of_lt hν)]⟩
    exact hν.trans (lt_of_not_ge fun hle =>
      ((effectiveRegularization_le_iff hξ hint hn hlam hν).1 hle).not_gt hlt)

/-- **Existence and uniqueness.** If `lam > 0`, or `lam = 0` and `n` is less than the number of
nonzero eigenvalues, the equation `∫ ξ / (ξ + ν) dμ + lam / ν = n` has exactly one positive
solution. -/
theorem existsUnique_integral_div_add_add_div_eq (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam)
    (h : 0 < lam ∨ ENNReal.ofReal n < μ (Function.support ξ)) :
    ∃! ν : ℝ, 0 < ν ∧ ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν = n := by
  have hpos := (effectiveRegularization_pos_iff hξ hint hn hlam).2 h
  exact ⟨_, ⟨hpos, (integral_div_add_add_div_eq_iff hξ hint hn hlam hpos).2 rfl⟩,
    fun ν hν => ((integral_div_add_add_div_eq_iff hξ hint hn hlam hν.1).1 hν.2).symm⟩

/-! ### Monotonicity and continuity -/

/-- The effective regularization increases with the spectrum and with the ridge parameter, and
decreases with the number of samples. -/
theorem effectiveRegularization_mono {ξ' : α → ℝ} {n' lam' : ℝ} (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ' x / (ξ' x + 1)) μ) (hle : ξ ≤ᵐ[μ] ξ') (hn' : 0 < n')
    (hn : n' ≤ n) (hlam : lam ≤ lam') :
    effectiveRegularization μ ξ n lam ≤ effectiveRegularization μ ξ' n' lam' := by
  refine csInf_le_csInf bddBelow_effectiveRegularization_set
    (effectiveRegularization_set_nonempty (hξ.trans hle) hint hn') fun ν hν => ⟨hν.1, ?_⟩
  have h1 := integral_div_add_le_integral_div_add hξ hint hle hν.1 le_rfl
  have h2 : lam / ν ≤ lam' / ν := div_le_div_of_nonneg_right hlam hν.1.le
  linarith [hν.2]

/-- The effective regularization increases strictly with the ridge parameter. -/
theorem effectiveRegularization_strictMonoOn (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) :
    StrictMonoOn (effectiveRegularization μ ξ n) (Ici 0) := by
  intro lam hlam lam' hlam' hlt
  have hpos : 0 < effectiveRegularization μ ξ n lam' :=
    (effectiveRegularization_pos_iff hξ hint hn hlam').2 (Or.inl (lt_of_le_of_lt hlam hlt))
  have heq := (integral_div_add_add_div_eq_iff hξ hint hn hlam' hpos).2 rfl
  rw [effectiveRegularization_lt_iff hξ hint hn hlam hpos]
  have : lam / effectiveRegularization μ ξ n lam' < lam' / effectiveRegularization μ ξ n lam' := by
    gcongr
  linarith

/-- **The effective regularization is continuous** in the number of samples `n > 0` and the ridge
parameter `lam ≥ 0` jointly. The case `lam = 0` is included: it is the ridgeless limit. -/
theorem continuousOn_effectiveRegularization (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) :
    ContinuousOn (fun p : ℝ × ℝ => effectiveRegularization μ ξ p.1 p.2) (Ioi 0 ×ˢ Ici 0) := by
  rintro ⟨n, lam⟩ ⟨hn, hlam⟩
  have hcont : ∀ ν : ℝ, Tendsto (fun p : ℝ × ℝ => ∫ x, ξ x / (ξ x + ν) ∂μ + p.2 / ν - p.1)
      (𝓝[Ioi 0 ×ˢ Ici 0] (n, lam)) (𝓝 (∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν - n)) := fun ν =>
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      ∫ x, ξ x / (ξ x + ν) ∂μ + p.2 / ν - p.1).continuousWithinAt
  refine tendsto_order.2 ⟨fun ν hν => ?_, fun ν hν => ?_⟩
  · rcases lt_or_ge ν 0 with h0 | h0
    · exact Eventually.of_forall fun p => h0.trans_le (effectiveRegularization_nonneg _ _ _ _)
    · obtain ⟨t, ht, htκ⟩ := exists_between hν
      have ht0 : 0 < t := h0.trans_lt ht
      have h1 : 0 < ∫ x, ξ x / (ξ x + t) ∂μ + lam / t - n := by
        rw [sub_pos, ← not_le, ← effectiveRegularization_le_iff hξ hint hn hlam ht0]
        exact htκ.not_ge
      filter_upwards [(hcont t).eventually (lt_mem_nhds h1), self_mem_nhdsWithin] with p hp hmem
      refine ht.trans (lt_of_not_ge fun hle => ?_)
      linarith [(effectiveRegularization_le_iff hξ hint hmem.1 hmem.2 ht0).1 hle]
  · have hν0 : 0 < ν := (effectiveRegularization_nonneg _ _ _ _).trans_lt hν
    have h1 : ∫ x, ξ x / (ξ x + ν) ∂μ + lam / ν - n < 0 :=
      sub_neg.2 ((effectiveRegularization_lt_iff hξ hint hn hlam hν0).1 hν)
    filter_upwards [(hcont ν).eventually (gt_mem_nhds h1), self_mem_nhdsWithin] with p hp hmem
    exact (effectiveRegularization_lt_iff hξ hint hmem.1 hmem.2 hν0).2 (by linarith)

/-- **The ridgeless limit:** as `lam` decreases to `0`, the effective regularization converges to
its value at `lam = 0`, for every `n > 0`. The limit is positive exactly when `n` is less than the
number of nonzero eigenvalues, by `effectiveRegularization_pos_iff`. -/
theorem tendsto_effectiveRegularization_nhdsGT_zero (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) :
    Tendsto (effectiveRegularization μ ξ n) (𝓝[>] 0) (𝓝 (effectiveRegularization μ ξ n 0)) := by
  have h := (continuousOn_effectiveRegularization hξ hint).comp
    (by fun_prop : ContinuousOn (fun lam : ℝ => (n, lam)) (Ici 0)) fun lam hlam => ⟨hn, hlam⟩
  exact (h 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- The ratio `lam / κ` increases with the ridge parameter. It is the effective number of samples
`n - ∫ ξ / (ξ + κ) dμ` that the regularization leaves over. -/
theorem monotoneOn_div_effectiveRegularization (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) :
    MonotoneOn (fun lam => lam / effectiveRegularization μ ξ n lam) (Ici 0) := by
  intro lam hlam lam' hlam' hle
  rcases (effectiveRegularization_nonneg μ ξ n lam).eq_or_lt with h0 | hpos
  · simpa [← h0] using div_nonneg hlam' (effectiveRegularization_nonneg μ ξ n lam')
  have hmono := effectiveRegularization_mono hξ hint (EventuallyLE.refl _ _) hn le_rfl hle
  have h1 := (integral_div_add_add_div_eq_iff hξ hint hn hlam hpos).2 rfl
  have h2 := (integral_div_add_add_div_eq_iff hξ hint hn hlam' (hpos.trans_le hmono)).2 rfl
  have h3 := integral_div_add_le_integral_div_add hξ hint (EventuallyLE.refl _ _) hpos hmono
  change lam / _ ≤ lam' / _
  linarith

/-! ### Bounds -/

/-- The effective regularization is at least `lam / n`. -/
theorem div_le_effectiveRegularization (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam) :
    lam / n ≤ effectiveRegularization μ ξ n lam := by
  refine le_of_forall_gt_imp_ge_of_dense fun ν hν => ?_
  have hν0 : 0 < ν := (effectiveRegularization_nonneg _ _ _ _).trans_lt hν
  have h := (effectiveRegularization_lt_iff hξ hint hn hlam hν0).1 hν
  rw [div_le_comm₀ hn hν0]
  linarith [integral_div_add_nonneg hξ hν0]

/-- **The second degrees of freedom stay below the number of samples:** at the effective
regularization `κ`, `n - ∫ (ξ / (ξ + κ)) ^ 2 dμ ≥ lam / κ`. The left side is the denominator in the
asymptotic bias and variance of ridge regression, so it is positive for `lam > 0`. -/
theorem div_effectiveRegularization_le_sub_integral_sq (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam)
    (hκ : 0 < effectiveRegularization μ ξ n lam) :
    lam / effectiveRegularization μ ξ n lam ≤
      n - ∫ x, (ξ x / (ξ x + effectiveRegularization μ ξ n lam)) ^ 2 ∂μ := by
  have h1 := (integral_div_add_add_div_eq_iff hξ hint hn hlam hκ).2 rfl
  have h2 := integral_sq_div_add_le hξ hκ.le (integrable_div_add_of_pos hξ hint hκ)
  linarith

/-- **Upper bound from a few large eigenvalues and the sum of the others.** If `B` has measure less
than `n`, then `κ ≤ (lam + ∫_{Bᶜ} ξ dμ) / (n - μ B)`. For `B = ∅` this is
`κ ≤ (lam + ∫ ξ dμ) / n`. -/
theorem effectiveRegularization_le_div (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hlam : 0 ≤ lam) {B : Set α}
    (hB : MeasurableSet B) (hBfin : μ B ≠ ∞) (hBn : μ.real B < n) (hBint : IntegrableOn ξ Bᶜ μ) :
    effectiveRegularization μ ξ n lam ≤ (lam + ∫ x in Bᶜ, ξ x ∂μ) / (n - μ.real B) := by
  have hn : 0 < n := measureReal_nonneg.trans_lt hBn
  have hI : 0 ≤ ∫ x in Bᶜ, ξ x ∂μ := setIntegral_nonneg_of_ae hξ
  rcases (effectiveRegularization_nonneg μ ξ n lam).eq_or_lt with h0 | hκ
  · rw [← h0]
    exact div_nonneg (by linarith) (by linarith)
  have heq := (integral_div_add_add_div_eq_iff hξ hint hn hlam hκ).2 rfl
  set κ := effectiveRegularization μ ξ n lam
  have hintκ := integrable_div_add_of_pos hξ hint hκ
  have h1 : ∫ x in B, ξ x / (ξ x + κ) ∂μ ≤ μ.real B := by
    rw [← setIntegral_one_eq_measureReal]
    refine setIntegral_mono_ae hintκ.integrableOn (integrableOn_const hBfin) ?_
    filter_upwards [hξ] with x hx
    have hx' : 0 ≤ ξ x := hx
    rw [div_le_one (by positivity)]
    linarith
  have h2 : ∫ x in Bᶜ, ξ x / (ξ x + κ) ∂μ ≤ (∫ x in Bᶜ, ξ x ∂μ) / κ := by
    rw [← integral_div]
    refine setIntegral_mono_ae hintκ.integrableOn (hBint.div_const κ) ?_
    filter_upwards [hξ] with x hx
    have hx' : 0 ≤ ξ x := hx
    gcongr
    linarith
  rw [← integral_add_compl hB hintκ] at heq
  have h3 : n - μ.real B ≤ (lam + ∫ x in Bᶜ, ξ x ∂μ) / κ := by
    rw [add_div]; linarith
  rwa [le_div_comm₀ hκ (by linarith)]

/-- **Lower bound from many large eigenvalues.** If `ξ ≥ t` on `B`, then `κ ≥ t (μ B / n - 1)`. So
`2 n` eigenvalues that are at least `t` give `κ ≥ t`. -/
theorem mul_sub_one_le_effectiveRegularization (hξ : 0 ≤ᵐ[μ] ξ)
    (hint : Integrable (fun x => ξ x / (ξ x + 1)) μ) (hn : 0 < n) (hlam : 0 ≤ lam) {B : Set α}
    (hBfin : μ B ≠ ∞) {t : ℝ} (ht : 0 ≤ t)
    (htB : ∀ᵐ x ∂μ.restrict B, t ≤ ξ x) :
    t * (μ.real B / n - 1) ≤ effectiveRegularization μ ξ n lam := by
  refine le_of_forall_gt_imp_ge_of_dense fun ν hν => ?_
  have hν0 : 0 < ν := (effectiveRegularization_nonneg _ _ _ _).trans_lt hν
  have h := (effectiveRegularization_lt_iff hξ hint hn hlam hν0).1 hν
  have hintν := integrable_div_add_of_pos hξ hint hν0
  have h1 : μ.real B * (t / (t + ν)) ≤ ∫ x, ξ x / (ξ x + ν) ∂μ := by
    calc μ.real B * (t / (t + ν)) = ∫ _x in B, t / (t + ν) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in B, ξ x / (ξ x + ν) ∂μ := by
          refine integral_mono_ae (integrableOn_const hBfin) hintν.integrableOn ?_
          filter_upwards [htB] with x hx
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
      _ ≤ ∫ x, ξ x / (ξ x + ν) ∂μ := by
          refine setIntegral_le_integral hintν ?_
          filter_upwards [hξ] with x hx using div_nonneg hx (add_nonneg hx hν0.le)
  have h2 : μ.real B * t ≤ n * (t + ν) := by
    have h3 : μ.real B * (t / (t + ν)) ≤ n := by linarith [div_nonneg hlam hν0.le]
    rwa [mul_div_assoc', div_le_iff₀ (by positivity)] at h3
  have h4 : t * (μ.real B / n - 1) = (μ.real B * t - n * t) / n := by field_simp
  rw [h4, div_le_iff₀ hn]
  linarith

/-! ### Sequences of eigenvalues -/

section Sequence

variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ξ : ι → ℝ}

omit [Countable ι] in
/-- For the counting measure and a summable `ξ ≥ 0`, the function `ξ / (ξ + 1)` is integrable. -/
theorem integrable_div_add_one_count (hξ : ∀ i, 0 ≤ ξ i) (hs : Summable ξ) :
    Integrable (fun i => ξ i / (ξ i + 1)) Measure.count :=
  (integrable_count_iff.2 hs.norm).div_add_const (Eventually.of_forall hξ) one_pos

/-- For the counting measure, the degrees of freedom of a summable family are the sum
`∑ i, ξ i / (ξ i + ν)`. -/
theorem integral_div_add_count (hξ : ∀ i, 0 ≤ ξ i) (hs : Summable ξ) (hν : 0 < ν) :
    ∫ i, ξ i / (ξ i + ν) ∂Measure.count = ∑' i, ξ i / (ξ i + ν) := by
  rw [integral_countable (integrable_div_add_of_pos (Eventually.of_forall hξ)
    (integrable_div_add_one_count hξ hs) hν)]
  simp [measureReal_def]

/-- For a summable family of eigenvalues `ξ i ≥ 0` and `lam > 0`, the equation
`∑ i, ξ i / (ξ i + ν) + lam / ν = n` has exactly one positive solution. -/
theorem existsUnique_tsum_div_add_add_div_eq {ι : Type*} [Countable ι] {ξ : ι → ℝ}
    (hξ : ∀ i, 0 ≤ ξ i) (hs : Summable ξ) (hn : 0 < n) (hlam : 0 < lam) :
    ∃! ν : ℝ, 0 < ν ∧ ∑' i, ξ i / (ξ i + ν) + lam / ν = n := by
  let _ : MeasurableSpace ι := ⊤
  have h := existsUnique_integral_div_add_add_div_eq (Eventually.of_forall hξ)
    (integrable_div_add_one_count hξ hs) hn hlam.le (Or.inl hlam)
  refine (existsUnique_congr fun ν => and_congr_right fun hν => ?_).1 h
  rw [integral_div_add_count hξ hs hν]

/-- **The ridgeless equation for a finite spectrum.** For positive `ξ` and `0 < n < #ι`, the
equation `∑ i, ξ i / (ξ i + ν) = n` has exactly one positive solution. -/
theorem existsUnique_sum_div_add_eq {ι : Type*} [Fintype ι] {ξ : ι → ℝ} (hξ : ∀ i, 0 < ξ i)
    (hn : 0 < n) (hcard : n < Fintype.card ι) :
    ∃! ν : ℝ, 0 < ν ∧ ∑ i, ξ i / (ξ i + ν) = n := by
  let _ : MeasurableSpace ι := ⊤
  have hsupp : Function.support ξ = Set.univ :=
    Set.eq_univ_of_forall fun i => (hξ i).ne'
  have hsum : Summable ξ := (hasSum_fintype ξ).summable
  have h := existsUnique_integral_div_add_add_div_eq (μ := Measure.count) (lam := 0)
    (Eventually.of_forall fun i => (hξ i).le)
    (integrable_div_add_one_count (fun i => (hξ i).le) hsum) hn le_rfl (Or.inr (by
      rw [hsupp, Measure.count_univ, ENat.card_eq_coe_fintype_card]
      exact (ENNReal.ofReal_lt_natCast (by
        rintro h0
        rw [h0, Nat.cast_zero] at hcard
        exact absurd (hn.trans hcard) (lt_irrefl _))).2 hcard))
  refine (existsUnique_congr fun ν => and_congr_right fun hν => ?_).1 h
  rw [integral_div_add_count (fun i => (hξ i).le) hsum hν, tsum_fintype, zero_div, add_zero]

/-- **Stability of the ridge equation near penalty `1`.** For eigenvalues in `[x₀, x₁]`, if
`∑ i, x i / (x i + 1)` is within `δ` per eigenvalue of `p`, then `∑ i, x i / (x i + κ) = p` has a
solution with `|κ - 1| ≤ δ (x₁ + 2)² / x₀`, provided this bound is at most `1 / 2`. -/
theorem exists_sum_div_add_eq_of_abs_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    {x0 x1 p δ : ℝ} (hx0 : 0 < x0) (hx : ∀ i, x i ∈ Set.Icc x0 x1)
    (h : |∑ i, x i / (x i + 1) - p| ≤ Fintype.card ι * δ) (hδ : δ * (x1 + 2) ^ 2 / x0 ≤ 1 / 2) :
    ∃ κ : ℝ, |κ - 1| ≤ δ * (x1 + 2) ^ 2 / x0 ∧ ∑ i, x i / (x i + κ) = p := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hx1 : 0 < x1 := hx0.trans_le ((hx i₀).1.trans (hx i₀).2)
  have hδ0 : 0 ≤ δ :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) (Nat.cast_pos.2 Fintype.card_pos)
  set η := δ * (x1 + 2) ^ 2 / x0 with hη
  have hη0 : 0 ≤ η := by positivity
  have hxpos (i : ι) : 0 < x i := hx0.trans_le (hx i).1
  have hgap {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : b = a + η) (hb : b ≤ 3 / 2) :
      ∑ i, x i / (x i + b) + Fintype.card ι * δ ≤ ∑ i, x i / (x i + a) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have ha' : 0 < x i + a := by linarith [hxpos i]
    have hb' : 0 < x i + b := by linarith [hxpos i]
    rw [← le_sub_iff_add_le', div_sub_div _ _ ha'.ne' hb'.ne', le_div_iff₀ (mul_pos ha' hb')]
    have hprod : (x i + a) * (x i + b) ≤ (x1 + 2) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith [(hx i).2]) (by linarith [(hx i).2]) hb'.le (by linarith)
    have hx0η : δ * (x1 + 2) ^ 2 = x0 * η := by rw [hη, mul_div_cancel₀ _ hx0.ne']
    refine (mul_le_mul_of_nonneg_left hprod hδ0).trans (hx0η.trans_le ?_)
    rw [hab]
    exact (mul_le_mul_of_nonneg_right (hx i).1 hη0).trans_eq (by ring)
  have hcont : ContinuousOn (fun κ => ∑ i, x i / (x i + κ)) (Set.Icc (1 - η) (1 + η)) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.div (by fun_prop)
      fun κ hκ => by linarith [hκ.1, hxpos i]
  have hlo := hgap (a := 1 - η) (b := 1) (by linarith) (by ring) (by norm_num)
  have hhi := hgap (a := 1) (b := 1 + η) (by norm_num) rfl (by linarith)
  rw [abs_le] at h
  obtain ⟨κ, hκ, hκp⟩ := intermediate_value_Icc' (by linarith : 1 - η ≤ 1 + η) hcont
    (show p ∈ Set.Icc _ _ from ⟨by linarith [h.1], by linarith [h.2]⟩)
  exact ⟨κ, abs_sub_le_iff.2 ⟨by linarith [hκ.2], by linarith [hκ.1]⟩, hκp⟩

/-- The sum `∑ i, (x i / (x i + κ))²` is Lipschitz in the penalty at `κ = 1`. -/
theorem abs_sum_sq_div_add_sub_le {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℝ}
    (hκ : 0 < κ) :
    |∑ i, (x i / (x i + κ)) ^ 2 - ∑ i, (x i / (x i + 1)) ^ 2| ≤
      Fintype.card ι * (2 * |κ - 1|) := by
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h0 := hx i
  have hk : 0 < x i + κ := by linarith
  have h1 : 0 < x i + 1 := by linarith
  set a := x i / (x i + κ) with ha
  set b := x i / (x i + 1) with hb
  have ha01 : a ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one hk).2 (by linarith)⟩
  have hb01 : b ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one h1).2 (by linarith)⟩
  have hab : a - b = a * (1 - κ) / (x i + 1) := by
    rw [ha, hb]
    field_simp
    ring
  have hle : |a - b| ≤ |κ - 1| := by
    rw [hab, abs_div, abs_mul, abs_of_nonneg ha01.1, abs_of_pos h1, abs_sub_comm,
      div_le_iff₀ h1]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha01.2).trans ?_
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha01.1 hb01.1)]
  exact mul_le_mul (by linarith [ha01.2, hb01.2]) hle (abs_nonneg _) zero_le_two

/-- Zero eigenvalues do not change the effective regularization: a spectrum `ξ` on `ι` and its
extension by zero along an injective map `e` have the same one. So a finite spectrum may be extended
by zeros to a sequence. -/
theorem effectiveRegularization_count_extend {ι' : Type*} [MeasurableSpace ι']
    [MeasurableSingletonClass ι'] {e : ι → ι'} (he : Function.Injective e) (n lam : ℝ) :
    effectiveRegularization Measure.count (Function.extend e ξ 0) n lam =
      effectiveRegularization Measure.count ξ n lam := by
  have hme : MeasurableEmbedding e :=
    ⟨he, measurable_of_countable e, fun {s} _ => (s.to_countable.image e).measurableSet⟩
  have hmap : (Measure.count : Measure ι).map e = Measure.count.restrict (range e) := by
    rw [← hme.map_comap]
    congr 1
    ext s hs
    rw [hme.comap_apply, Measure.count_injective_image he]
  have h : ∀ ν : ℝ, ∫ x, Function.extend e ξ 0 x / (Function.extend e ξ 0 x + ν) ∂Measure.count =
      ∫ i, ξ i / (ξ i + ν) ∂Measure.count := fun ν => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := range e), ← hmap, hme.integral_map]
    · simp [he.extend_apply]
    · intro x hx
      simp [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hx ⟨i, hi⟩]
  simp only [effectiveRegularization_def, h]

end Sequence

private theorem measureReal_count_range (N : ℕ) :
    Measure.count.real ((Finset.range N : Finset ℕ) : Set ℕ) = N := by
  rw [measureReal_def, Measure.count_apply_finset]
  simp

private theorem setIntegral_compl_range_count {ξ : ℕ → ℝ} (hs : Summable ξ) (N : ℕ) :
    ∫ k in ((Finset.range N : Finset ℕ) : Set ℕ)ᶜ, ξ k ∂Measure.count = ∑' k, ξ (k + N) := by
  have hB : MeasurableSet ((Finset.range N : Finset ℕ) : Set ℕ)ᶜ := .of_discrete
  have hs' : Summable (((Finset.range N : Finset ℕ) : Set ℕ)ᶜ.indicator ξ) := hs.indicator _
  rw [← integral_indicator hB, integral_countable (integrable_count_iff.2 hs'.norm)]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [← hs'.sum_add_tsum_nat_add N, Finset.sum_eq_zero fun k hk => indicator_of_notMem
    (by simpa using hk) _, zero_add]
  exact tsum_congr fun k => indicator_of_mem (by simp) _

/-- **The effective regularization of a power-law spectrum, upper bound.** If
`0 ≤ ξ k ≤ C (k + 1) ^ (-a)` with `a > 1`, then
`κ ≤ 2 lam / n + C 4 ^ a / (a - 1) * n ^ (-a)` for every `n > 0` and `lam ≥ 0`. -/
theorem effectiveRegularization_count_le_of_le_rpow {ξ : ℕ → ℝ} {a C : ℝ} (ha : 1 < a)
    (hξ : ∀ k, 0 ≤ ξ k) (hC : ∀ k : ℕ, ξ k ≤ C * ((k : ℝ) + 1) ^ (-a)) (hn : 0 < n)
    (hlam : 0 ≤ lam) :
    effectiveRegularization Measure.count ξ n lam ≤
      2 * lam / n + C * 4 ^ a / (a - 1) * n ^ (-a) := by
  have hC0 : 0 ≤ C := by simpa using (hξ 0).trans (hC 0)
  have hpow : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-a) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -a < -1))
  have hs : Summable ξ := (hpow.mul_left C).of_nonneg_of_le hξ hC
  have hn2 : 0 < n / 2 := by positivity
  set N := ⌊n / 2⌋₊
  have hN : (N : ℝ) ≤ n / 2 := Nat.floor_le hn2.le
  have htail : ∑' k, ξ (k + N) ≤ C * (2 ^ a * ((n / 2) ^ (1 - a) / (a - 1))) := by
    have hpowN : Summable fun k : ℕ => ((k : ℝ) + N + 1) ^ (-a) := by
      simpa using (summable_nat_add_iff N).2 hpow
    calc ∑' k, ξ (k + N) ≤ ∑' k : ℕ, C * ((k : ℝ) + N + 1) ^ (-a) :=
          ((summable_nat_add_iff N).2 hs).tsum_le_tsum
            (fun k => by simpa using hC (k + N)) (hpowN.mul_left C)
      _ = C * ∑' k : ℕ, ((k : ℝ) + N + 1) ^ (-a) := tsum_mul_left
      _ ≤ _ := by
          gcongr
          exact Real.tsum_rpow_neg_add_le ha hn2 (Nat.lt_floor_add_one _).le
  have hT0 : 0 ≤ ∑' k, ξ (k + N) := tsum_nonneg fun k => hξ _
  have h := effectiveRegularization_le_div (Eventually.of_forall hξ)
    (integrable_div_add_one_count hξ hs) (n := n) hlam (B := ((Finset.range N : Finset ℕ) : Set ℕ))
    .of_discrete (by simp) (by rw [measureReal_count_range]; linarith)
    (integrable_count_iff.2 hs.norm).integrableOn
  rw [measureReal_count_range, setIntegral_compl_range_count hs] at h
  calc effectiveRegularization Measure.count ξ n lam
      ≤ (lam + ∑' k, ξ (k + N)) / (n - N) := h
    _ ≤ (lam + C * (2 ^ a * ((n / 2) ^ (1 - a) / (a - 1)))) / (n / 2) := by
        exact div_le_div₀ (add_nonneg hlam (hT0.trans htail)) (by linarith) hn2 (by linarith)
    _ = 2 * lam / n + C * 2 ^ a / (a - 1) * ((n / 2) ^ (1 - a) / (n / 2)) := by
        field_simp
    _ = _ := by
        rw [← Real.rpow_sub_one hn2.ne', show 1 - a - 1 = -a by ring,
          Real.div_rpow hn.le zero_le_two,
          Real.rpow_neg zero_le_two, show (4 : ℝ) = 2 * 2 by norm_num,
          Real.mul_rpow two_pos.le two_pos.le]
        field_simp

/-- **The effective regularization of a power-law spectrum, lower bound.** If
`ξ k ≥ c (k + 1) ^ (-a)`, `a ≥ 0`, for the first `2 n` eigenvalues, then
`κ ≥ c (2 n + 1) ^ (-a)`. The other eigenvalues are arbitrary, so the bound applies to a spectrum in
dimension `d ≥ 2 n`. -/
theorem mul_rpow_le_effectiveRegularization_count {ξ : ℕ → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hξ : ∀ k, 0 ≤ ξ k) (hs : Summable ξ)
    (hle : ∀ k : ℕ, (k : ℝ) < 2 * n → c * ((k : ℝ) + 1) ^ (-a) ≤ ξ k) (hn : 0 < n)
    (hlam : 0 ≤ lam) :
    c * (2 * n + 1) ^ (-a) ≤ effectiveRegularization Measure.count ξ n lam := by
  have ht : 0 ≤ c * (2 * n + 1) ^ (-a) := by positivity
  have h := mul_sub_one_le_effectiveRegularization (Eventually.of_forall hξ)
    (integrable_div_add_one_count hξ hs) hn hlam (B := ((Finset.range ⌈2 * n⌉₊ : Finset ℕ) : Set ℕ))
    (by simp) ht (by
      refine ae_restrict_of_forall_mem .of_discrete fun k hk => ?_
      have hk' : (k : ℝ) < 2 * n := Nat.lt_ceil.1 (by simpa using hk)
      refine le_trans ?_ (hle k hk')
      gcongr ?_ * ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
  rw [measureReal_count_range] at h
  refine le_trans (le_mul_of_one_le_right ht ?_) h
  have : 2 * n / n ≤ (⌈2 * n⌉₊ : ℝ) / n := by gcongr; exact Nat.le_ceil _
  rw [mul_div_cancel_right₀ _ hn.ne'] at this
  linarith

/-- **The order of the effective regularization of a power-law spectrum.** If the eigenvalues are
comparable to `(k + 1) ^ (-a)` with `a > 1`, where the lower bound is needed only for the first
`2 n` of them, then for `n ≥ 1` and `lam ≥ 0` the effective regularization is comparable to
`lam / n + n ^ (-a)`, with constants that depend only on `a`, `c` and `C`. -/
theorem effectiveRegularization_count_mem_Icc {ξ : ℕ → ℝ} {a c C : ℝ} (ha : 1 < a) (hc : 0 ≤ c)
    (hξ : ∀ k, 0 ≤ ξ k) (hle : ∀ k : ℕ, (k : ℝ) < 2 * n → c * ((k : ℝ) + 1) ^ (-a) ≤ ξ k)
    (hC : ∀ k : ℕ, ξ k ≤ C * ((k : ℝ) + 1) ^ (-a)) (hn : 1 ≤ n) (hlam : 0 ≤ lam) :
    effectiveRegularization Measure.count ξ n lam ∈
      Icc ((lam / n + c * 3 ^ (-a) * n ^ (-a)) / 2)
        (2 * lam / n + C * 4 ^ a / (a - 1) * n ^ (-a)) := by
  have hn0 : 0 < n := by linarith
  have hs : Summable ξ := by
    refine .of_nonneg_of_le hξ hC (.mul_left C ?_)
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -a < -1))
  refine ⟨?_, effectiveRegularization_count_le_of_le_rpow ha hξ hC hn0 hlam⟩
  have h1 := div_le_effectiveRegularization (Eventually.of_forall hξ)
    (integrable_div_add_one_count hξ hs) hn0 hlam
  have h2 := mul_rpow_le_effectiveRegularization_count (by linarith) hc hξ hs hle hn0 hlam
  have h3 : c * 3 ^ (-a) * n ^ (-a) ≤ c * (2 * n + 1) ^ (-a) := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hn0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) hc
  linarith

end MeasureTheory

/-- `A (A + ν)⁻¹` is the function `x ↦ x / (x + ν)` of the Hermitian matrix `A`, when `-ν` is not
an eigenvalue of `A`. -/
theorem Matrix.IsHermitian.mul_inv_add_smul_one_eq_cfc {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {ν : ℝ}
    (hν : ∀ i, hA.eigenvalues i + ν ≠ 0) :
    A * (A + (ν : 𝕜) • 1)⁻¹ = cfc (fun x : ℝ => x * (x + ν)⁻¹) A := by
  have hsa : IsSelfAdjoint A := hA
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f =>
    (Matrix.finite_real_spectrum (A := A)).continuousOn f
  have hne : ∀ x ∈ spectrum ℝ A, x + ν ≠ 0 := fun x hx => by
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hν i
  have hadd : cfc (fun x : ℝ => x + ν) A = A + (ν : 𝕜) • 1 := by
    rw [cfc_add_const ν (fun x => x) A (hcont _), cfc_id' ℝ A, Algebra.algebraMap_eq_smul_one,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hmul : cfc (fun x : ℝ => (x + ν)⁻¹) A * (A + (ν : 𝕜) • 1) = 1 := by
    rw [← hadd, ← _root_.cfc_mul _ _ A (hcont _) (hcont _), ← cfc_one ℝ A]
    exact cfc_congr fun x hx => inv_mul_cancel₀ (hne x hx)
  rw [Matrix.inv_eq_left_inv hmul]
  nth_rewrite 1 [← cfc_id' ℝ A]
  rw [← _root_.cfc_mul _ _ A (hcont _) (hcont _)]

/-- The trace of a power of `A (A + ν)⁻¹` over the eigenvalues `lam i` of the Hermitian matrix `A`,
when `-ν` is none of them. -/
theorem Matrix.IsHermitian.trace_mul_inv_add_smul_one_pow {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {ν : ℝ}
    (hν : ∀ i, hA.eigenvalues i + ν ≠ 0) (k : ℕ) :
    ((A * (A + (ν : 𝕜) • 1)⁻¹) ^ k).trace =
      ∑ i, (((hA.eigenvalues i / (hA.eigenvalues i + ν)) ^ k : ℝ) : 𝕜) := by
  have hsa : IsSelfAdjoint A := hA
  rw [hA.mul_inv_add_smul_one_eq_cfc hν,
    ← cfc_pow _ k A ((Matrix.finite_real_spectrum (A := A)).continuousOn _), hA.trace_cfc]
  simp only [div_eq_mul_inv]

/-- The degrees of freedom of a Hermitian matrix in terms of the resolvent:
`tr (A (A + ν)⁻¹) = ∑ i, lam i / (lam i + ν)`, where `lam i` are the eigenvalues and `-ν` is none of
them. -/
theorem Matrix.IsHermitian.trace_mul_inv_add_smul_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {ν : ℝ}
    (hν : ∀ i, hA.eigenvalues i + ν ≠ 0) :
    (A * (A + (ν : 𝕜) • 1)⁻¹).trace =
      ∑ i, ((hA.eigenvalues i / (hA.eigenvalues i + ν) : ℝ) : 𝕜) := by
  simpa using hA.trace_mul_inv_add_smul_one_pow hν 1
