/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Statistics.Nonparametric.GoodnessOfFit
import LeanMachineLearning.ForMathlib.Probability.QuadraticEmpiricalProcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.Quantile

/-!
# The Cramér–von Mises and Anderson–Darling statistics

Let `F` be the distribution function of a probability measure `P` on the real line and `F_x` the
empirical distribution function of `n` independent points. For a weight `w ≥ 0` and a measure `ν`
let `Z² = n ∫ w (F_x - F)² dν`. Then `𝔼 Z² = ∫ w F (1 - F) dν` for every sample size, and this
number bounds the variance of `Z`.

For continuous `F` and `ν = P` the weight `1` gives the Cramér–von Mises statistic, with
`𝔼 Z² = 1 / 6`. The weight `1 / (F (1 - F))` gives the Anderson–Darling statistic, with
`𝔼 Z² = 1`.

## Main results

* `ProbabilityTheory.memLp_sqrt_card_mul_integral_mul_sq_empiricalCdf_sub`: a general weight.
* `ProbabilityTheory.memLp_sqrt_cvmStatistic`: the Cramér–von Mises statistic.
* `ProbabilityTheory.memLp_sqrt_andersonDarling`: the Anderson–Darling statistic.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.38 and 13.39.
-/

public section

open Function MeasureTheory Set TauCeti

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ] [Nonempty κ] (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Weighted quadratic statistics of the empirical distribution function.** For a weight `w ≥ 0`
let `Z² = n ∫ w (F_x - F)² dν`. Then `𝔼 Z² = ∫ w F (1 - F) dν`, and this number bounds `(𝔼 Z)²` and
the variance of `Z`. -/
theorem memLp_sqrt_card_mul_integral_mul_sq_empiricalCdf_sub {ν : Measure ℝ} [SFinite ν] {w : ℝ → ℝ}
    (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t)
    (hi : Integrable (fun t ↦ w t * (cdf P t * (1 - cdf P t))) ν) :
    let Z (x : κ → ℝ) := √(Fintype.card κ * ∫ t, w t * (empiricalCdf x t - cdf P t) ^ 2 ∂ν)
    let V := ∫ t, w t * (cdf P t * (1 - cdf P t)) ∂ν
    MemLp Z 2 (Measure.pi fun _ : κ ↦ P) ∧ ∫ x, Z x ^ 2 ∂Measure.pi (fun _ : κ ↦ P) = V ∧
      ∫ x, Z x ∂Measure.pi (fun _ : κ ↦ P) ≤ √V ∧ Var[Z; Measure.pi fun _ : κ ↦ P] ≤ V := by
  set g : ℝ → ℝ → ℝ := fun t y ↦ √(w t) * (Iic t).indicator 1 y
  have hg : Measurable (uncurry g) := by
    have h : uncurry g = fun p ↦ √(w p.1) * {p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 p := by
      ext p
      simp [g, uncurry, indicator_apply]
    rw [h]
    exact (hw.comp measurable_fst).sqrt.mul
      (measurable_one.indicator (measurableSet_le measurable_snd measurable_fst))
  have hL (t : ℝ) : MemLp ((Iic t).indicator (1 : ℝ → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet
  have hvar (t : ℝ) : Var[g t; P] = w t * (cdf P t * (1 - cdf P t)) := by
    rw [variance_const_mul, Real.sq_sqrt (hw0 t), variance_indicator_one measurableSet_Iic,
      cdf_eq_real]
  have hdev (x : κ → ℝ) (t : ℝ) : (finiteMean ℝ (fun i ↦ g t (x i)) - ∫ y, g t y ∂P) ^ 2 =
      w t * (empiricalCdf x t - cdf P t) ^ 2 := by
    rw [integral_const_mul, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
    rw [empiricalCdf_eq_finiteMean]
    simp only [g, finiteMean_eq_inv_smul_sum, ← Finset.mul_sum, smul_eq_mul,
      mul_left_comm _ √(w t)]
    rw [← mul_sub, mul_pow, Real.sq_sqrt (hw0 t)]
  have h := memLp_sqrt_card_mul_integral_sq_finiteMean_sub (κ := κ) hg
    (.of_forall fun t ↦ (hL t).const_mul _) (by simpa only [hvar] using hi)
  simpa only [hdev, hvar] using h

/-- **The mean and the variance of the Cramér–von Mises statistic** (Boucheron, Lugosi and Massart,
Exercise 13.38). For a law with a continuous distribution function and every sample size, the square
root `Z` of the statistic satisfies `𝔼 Z² = 1 / 6`, so `𝔼 Z ≤ 1 / √6` and `Var Z ≤ 1 / 6`. -/
theorem memLp_sqrt_cvmStatistic (hP : Continuous (cdf P)) :
    let Z (x : κ → ℝ) := √(cvmStatistic P x)
    MemLp Z 2 (Measure.pi fun _ : κ ↦ P) ∧ ∫ x, Z x ^ 2 ∂Measure.pi (fun _ : κ ↦ P) = 1 / 6 ∧
      ∫ x, Z x ∂Measure.pi (fun _ : κ ↦ P) ≤ √(1 / 6) ∧
      Var[Z; Measure.pi fun _ : κ ↦ P] ≤ 1 / 6 := by
  have := (Measure.continuous_cdf_iff P).1 hP
  have hc : Continuous fun u : ℝ ↦ u * (1 - u) := by fun_prop
  have hV : ∫ t, cdf P t * (1 - cdf P t) ∂P = 1 / 6 := by
    have h := integral_map (μ := P) (cdf P).mono.measurable.aemeasurable
      (f := fun u ↦ u * (1 - u)) hc.aestronglyMeasurable
    rw [Measure.cdf_map_eq_volume_restrict] at h
    rw [← h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [mul_sub, mul_one, ← sq]
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _), integral_id, integral_pow]
    norm_num
  have hi : Integrable (fun t ↦ 1 * (cdf P t * (1 - cdf P t))) P := by
    refine .of_bound ((measurable_const.mul (hc.measurable.comp
      (cdf P).mono.measurable))).aestronglyMeasurable 1 (.of_forall fun t ↦ ?_)
    have h0 := cdf_nonneg P t
    have h1 := cdf_le_one P t
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg h0 (sub_nonneg.2 h1))]
    exact (mul_le_of_le_one_left (sub_nonneg.2 h1) h1).trans (sub_le_self _ h0)
  have h := memLp_sqrt_card_mul_integral_mul_sq_empiricalCdf_sub (κ := κ) P measurable_const
    (fun _ ↦ zero_le_one) hi
  simpa only [one_mul, ← cvmStatistic_def, hV] using h

/-- **The mean and the variance of the Anderson–Darling statistic** (Boucheron, Lugosi and Massart,
Exercise 13.39). For a law with a continuous distribution function and every sample size, the square
root `Z` of the statistic satisfies `𝔼 Z² = 1`, so `𝔼 Z ≤ 1` and `Var Z ≤ 1`. -/
theorem memLp_sqrt_andersonDarling (hP : Continuous (cdf P)) :
    let Z (x : κ → ℝ) := √(Fintype.card κ *
      ∫ t, (empiricalCdf x t - cdf P t) ^ 2 / (cdf P t * (1 - cdf P t)) ∂P)
    MemLp Z 2 (Measure.pi fun _ : κ ↦ P) ∧ ∫ x, Z x ^ 2 ∂Measure.pi (fun _ : κ ↦ P) = 1 ∧
      ∫ x, Z x ∂Measure.pi (fun _ : κ ↦ P) ≤ 1 ∧ Var[Z; Measure.pi fun _ : κ ↦ P] ≤ 1 := by
  have := (Measure.continuous_cdf_iff P).1 hP
  have hmem : ∀ᵐ t ∂P, cdf P t ∈ Ioo (0 : ℝ) 1 := by
    refine ae_of_ae_map (cdf P).mono.measurable.aemeasurable (p := (· ∈ Ioo (0 : ℝ) 1)) ?_
    rw [Measure.cdf_map_eq_volume_restrict, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have h1 : (fun t ↦ (cdf P t * (1 - cdf P t))⁻¹ * (cdf P t * (1 - cdf P t))) =ᵐ[P] fun _ ↦ 1 :=
    hmem.mono fun t ht ↦ inv_mul_cancel₀ (mul_pos ht.1 (sub_pos.2 ht.2)).ne'
  have hm : Measurable fun t ↦ (cdf P t * (1 - cdf P t))⁻¹ :=
    ((cdf P).mono.measurable.mul (measurable_const.sub (cdf P).mono.measurable)).inv
  have h := memLp_sqrt_card_mul_integral_mul_sq_empiricalCdf_sub (κ := κ) P hm
    (fun t ↦ inv_nonneg.2 (mul_nonneg (cdf_nonneg P t) (sub_nonneg.2 (cdf_le_one P t))))
    ((integrable_const 1).congr h1.symm)
  rw [integral_congr_ae h1] at h
  simpa only [div_eq_inv_mul, integral_const, probReal_univ, one_smul, Real.sqrt_one] using h

end ProbabilityTheory
