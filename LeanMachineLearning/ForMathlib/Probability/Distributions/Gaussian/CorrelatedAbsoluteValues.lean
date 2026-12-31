/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Normed.Module.NormSMulAdd
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# The absolute values of two correlated Gaussian variables

Let `z` and `G` be real numbers and `y = a z + b G`. If `z` and `G` are independent standard
Gaussian variables, `a = s` and `b = √(1 - s ^ 2)`, then `(z, y)` is a Gaussian pair with the
correlation `s`. This file bounds the distance `||y| - |z||` of the absolute values: it is smaller
than `r` with probability at most `2 r / b`, and for `|a| ≤ 1` it is at least `(1 - |a| + |b|) t`
with probability at most `2 exp (-t ^ 2 / 2)`.

## Main results

* `ProbabilityTheory.measureReal_abs_abs_add_mul_sub_abs_lt_le`: the distance is rarely very small,
  for fixed `z`.
* `ProbabilityTheory.measureReal_lt_abs_abs_mul_add_mul_sub_abs_le`: the distance is rarely large,
  for fixed `z` with `|z| ≤ 1`.
* `ProbabilityTheory.measureReal_prod_le_abs_abs_mul_add_mul_sub_abs_le`: the distance is rarely
  large, for Gaussian `z`.
* `ProbabilityTheory.ae_abs_mul_add_mul_ne_abs`: the distance is almost surely not zero.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {a b r t u z σ : ℝ}

/-- For a standard Gaussian variable `G` and `σ > 0` the number `c + σ G` is in `(-r, r)` with
probability at most `r / σ`. -/
theorem measureReal_abs_add_mul_lt_le (hσ : 0 < σ) (hr : 0 ≤ r) (c : ℝ) :
    (gaussianReal 0 1).real {y | |c + σ * y| < r} ≤ r / σ := by
  have hsub : {y | |c + σ * y| < r} ⊆ Metric.closedBall (-c / σ) (r / σ) := fun y hy => by
    have h : y - -c / σ = (c + σ * y) / σ := by
      field_simp
      ring
    rw [Metric.mem_closedBall, Real.dist_eq, h]
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (le_of_lt hy) hσ.le
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans
    ((TauCeti.Probability.gaussianReal_closedBall_le 0 one_ne_zero _ _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) ?_))))
  rw [NNReal.coe_one, mul_one]
  exact Real.sqrt_le_one.2 ((div_le_one Real.pi_pos).2 Real.two_le_pi)

/-- For a standard Gaussian variable `G` and `σ > 0` the absolute values `|c + σ G|` and `|z|`
differ by less than `r` with probability at most `2 r / σ`. -/
theorem measureReal_abs_abs_add_mul_sub_abs_lt_le (hσ : 0 < σ) (hr : 0 ≤ r) (c z : ℝ) :
    (gaussianReal 0 1).real {y | |(|c + σ * y| - |z|)| < r} ≤ 2 * (r / σ) := by
  have hsub : {y | |(|c + σ * y| - |z|)| < r} ⊆
      {y | |(c - |z|) + σ * y| < r} ∪ {y | |(c + |z|) + σ * y| < r} := by
    intro y hy
    rw [mem_ofPred_eq] at hy
    rcases abs_cases (c + σ * y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hy
    · refine Or.inl ?_
      rw [mem_ofPred_eq]
      convert hy using 2
      ring
    · refine Or.inr ?_
      rw [mem_ofPred_eq, ← abs_neg]
      convert hy using 2
      ring
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ r / σ + r / σ := add_le_add (measureReal_abs_add_mul_lt_le hσ hr _)
        (measureReal_abs_add_mul_lt_le hσ hr _)
    _ = 2 * (r / σ) := by ring

/-- For a standard Gaussian variable `G`, `|z| ≤ 1` and `|a| ≤ 1` the absolute values
`|a z + b G|` and `|z|` differ by more than `u ≥ 1 - |a| + |b| t` with probability at most
`exp (-t ^ 2 / 2)`, for `t ≥ 0`. -/
theorem measureReal_lt_abs_abs_mul_add_mul_sub_abs_le (ha : |a| ≤ 1) (hz : |z| ≤ 1) (ht : 0 ≤ t)
    (hu : 1 - |a| + |b| * t ≤ u) :
    (gaussianReal 0 1).real {y | u < |(|a * z + b * y| - |z|)|} ≤ Real.exp (-t ^ 2 / 2) := by
  have htail := TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le 0 1 ht
  refine (measureReal_mono (s₂ := {y | t ≤ |y - 0|}) fun y hy => ?_).trans (by simpa using htail)
  rw [mem_ofPred_eq] at hy
  by_contra hty
  have hty' : |y| < t := by simpa using hty
  have h1 := mul_le_mul_of_nonneg_left hty'.le (abs_nonneg b)
  have h2 := mul_le_mul_of_nonneg_left hz (sub_nonneg.2 ha)
  have h3 := abs_norm_smul_add_sub_norm_le (𝕜 := ℝ) ha z (b * y)
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul] at h3
  linarith

/-- For independent standard Gaussian variables `z` and `G` and `|a| ≤ 1` the absolute values
`|a z + b G|` and `|z|` differ by at least `u ≥ (1 - |a| + |b|) t` with probability at most
`2 exp (-t ^ 2 / 2)`, for `t ≥ 0`, if `u > 0`. -/
theorem measureReal_prod_le_abs_abs_mul_add_mul_sub_abs_le (ha : |a| ≤ 1) (ht : 0 ≤ t)
    (hu0 : 0 < u) (hu : (1 - |a| + |b|) * t ≤ u) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {x | u ≤ |(|a * x.1 + b * x.2| - |x.1|)|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have htail : (gaussianReal 0 1).real {y | t ≤ |y|} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le 0 1 ht
  have hsub : {x : ℝ × ℝ | u ≤ |(|a * x.1 + b * x.2| - |x.1|)|} ⊆
      {y | t ≤ |y|} ×ˢ univ ∪ univ ×ˢ {y | t ≤ |y|} := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    by_contra h
    simp only [mem_union, mem_prod, mem_ofPred_eq, mem_univ, and_true, true_and, not_or,
      not_le] at h
    have h1 := abs_norm_smul_add_sub_norm_le (𝕜 := ℝ) ha x.1 (b * x.2)
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h.1.le (sub_nonneg.2 ha)
    rcases (abs_nonneg b).eq_or_lt with h4 | h4
    · rcases (sub_nonneg.2 ha).eq_or_lt with h5 | h5
      · rw [← h4, ← h5] at h1
        linarith
      · rw [← h4] at h1 hu
        linarith [mul_lt_mul_of_pos_left h.1 h5]
    · linarith [mul_lt_mul_of_pos_left h.2 h4]
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / 2) + Real.exp (-t ^ 2 / 2) := by
        rw [measureReal_prod_prod, measureReal_prod_prod]
        simpa using add_le_add htail htail
    _ = 2 * Real.exp (-t ^ 2 / 2) := by ring

/-- Let `z` have any law and let `G` be an independent standard Gaussian variable. For `b ≠ 0` the
absolute values `|a z + b G|` and `|z|` are almost surely different. -/
theorem ae_abs_mul_add_mul_ne_abs (μ : Measure ℝ) (a : ℝ) (hb : b ≠ 0) :
    ∀ᵐ x ∂μ.prod (gaussianReal 0 1), |a * x.1 + b * x.2| ≠ |x.1| := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hm : MeasurableSet {x : ℝ × ℝ | |a * x.1 + b * x.2| ≠ |x.1|} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun z => ?_)
  refine measure_mono_null (t := {(z - a * z) / b, (-z - a * z) / b})
    (fun y hy => ?_) ((toFinite _).measure_zero _)
  have hy' : |a * z + b * y| = |z| := by simpa using hy
  rcases abs_eq_abs.1 hy' with h | h
  · exact Or.inl ((eq_div_iff hb).2 (by linarith))
  · exact Or.inr ((eq_div_iff hb).2 (by linarith))

end ProbabilityTheory
