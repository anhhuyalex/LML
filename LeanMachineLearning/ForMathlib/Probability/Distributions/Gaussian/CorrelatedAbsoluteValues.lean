/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# The absolute values of two correlated Gaussian variables

Let `z` and `G` be real numbers and `y = s z + √(1 - s ^ 2) G` with `s ^ 2 ≤ 1`. If `z` and `G` are
independent standard Gaussian variables, then `(z, y)` is a Gaussian pair with the correlation `s`.
This file bounds the distance `||y| - |z||` of the absolute values. It is of the order
`√(1 - s ^ 2)`: it is smaller than `r` with probability at most `2 r / √(1 - s ^ 2)`, and it is
larger than `2 √(1 - s ^ 2) t` with probability at most `4 exp (-t ^ 2 / 2)`.

## Main results

* `ProbabilityTheory.measureReal_abs_abs_add_mul_sub_abs_lt_le`: the distance is rarely very small,
  for fixed `z`.
* `ProbabilityTheory.measureReal_lt_abs_abs_correlated_sub_abs_le`: the distance is rarely large,
  for fixed `z` with `|z| ≤ 1`.
* `ProbabilityTheory.measureReal_prod_le_abs_abs_correlated_sub_abs_le`: the distance is rarely
  large, for Gaussian `z`.
* `ProbabilityTheory.ae_abs_correlated_ne_abs`: the distance is almost surely not zero.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {r u s t z σ : ℝ}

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

/-- For `s ^ 2 ≤ 1` the absolute values of `s z + √(1 - s ^ 2) y` and `z` differ by at most
`(1 - s ^ 2) |z| + √(1 - s ^ 2) |y|`. -/
theorem abs_abs_correlated_sub_abs_le (hs : s ^ 2 ≤ 1) (z y : ℝ) :
    |(|s * z + √(1 - s ^ 2) * y| - |z|)| ≤ (1 - s ^ 2) * |z| + √(1 - s ^ 2) * |y| := by
  have hs1 : |s| ≤ 1 := (sq_le_one_iff_abs_le_one s).1 hs
  have h1 : |(|s * z + √(1 - s ^ 2) * y| - |s * z|)| ≤ √(1 - s ^ 2) * |y| := by
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : |(|s * z| - |z|)| ≤ (1 - s ^ 2) * |z| := by
    have h : |s| * |z| - |z| = -((1 - |s|) * |z|) := by ring
    rw [abs_mul, h, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hs1) (abs_nonneg z))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg z)
    rw [← sq_abs s]
    exact sub_le_sub_left (pow_le_of_le_one (abs_nonneg s) hs1 two_ne_zero) 1
  linarith [abs_sub_le |s * z + √(1 - s ^ 2) * y| |s * z| |z|]

/-- For a standard Gaussian variable `G`, `|z| ≤ 1` and `s ^ 2 ≤ 1` the absolute values
`|s z + √(1 - s ^ 2) G|` and `|z|` differ by more than `1 - s ^ 2 + √(1 - s ^ 2) t` with probability
at most `2 exp (-t ^ 2 / 2)`, for `t ≥ 0`. -/
theorem measureReal_lt_abs_abs_correlated_sub_abs_le (hs : s ^ 2 ≤ 1) (hz : |z| ≤ 1) (ht : 0 ≤ t)
    (hu : 1 - s ^ 2 + √(1 - s ^ 2) * t ≤ u) :
    (gaussianReal 0 1).real {y | u < |(|s * z + √(1 - s ^ 2) * y| - |z|)|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have htail := (hasSubgaussianMGF_id_gaussianReal 1).measureReal_abs_ge_le ht
  refine (measureReal_mono (s₂ := {y | t ≤ |id y|}) fun y hy => ?_).trans (by simpa using htail)
  rw [mem_ofPred_eq] at hy
  by_contra hty
  have hty' : |y| < t := by simpa using hty
  have h1 := mul_le_mul_of_nonneg_left hty'.le (Real.sqrt_nonneg (1 - s ^ 2))
  have h2 := mul_le_mul_of_nonneg_left hz (sub_nonneg.2 hs)
  linarith [abs_abs_correlated_sub_abs_le hs z y]

/-- For independent standard Gaussian variables `z` and `G` and `s ^ 2 ≤ 1` the absolute values
`|s z + √(1 - s ^ 2) G|` and `|z|` differ by at least `u ≥ 2 √(1 - s ^ 2) t` with probability at
most `4 exp (-t ^ 2 / 2)`, for `t ≥ 0`, if `u > 0`. -/
theorem measureReal_prod_le_abs_abs_correlated_sub_abs_le (hs : s ^ 2 ≤ 1) (ht : 0 ≤ t)
    (hu0 : 0 < u) (hu : 2 * √(1 - s ^ 2) * t ≤ u) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {x | u ≤ |(|s * x.1 + √(1 - s ^ 2) * x.2| - |x.1|)|} ≤ 4 * Real.exp (-t ^ 2 / 2) := by
  have h0 := Real.sqrt_nonneg (1 - s ^ 2)
  have h1 : 1 - s ^ 2 ≤ √(1 - s ^ 2) := Real.le_sqrt_of_sq_le
    (pow_le_of_le_one (sub_nonneg.2 hs) (sub_le_self 1 (sq_nonneg s)) two_ne_zero)
  have htail : (gaussianReal 0 1).real {y | t ≤ |y|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
    simpa using (hasSubgaussianMGF_id_gaussianReal 1).measureReal_abs_ge_le ht
  have hsub : {x : ℝ × ℝ | u ≤ |(|s * x.1 + √(1 - s ^ 2) * x.2| - |x.1|)|} ⊆
      {y | t ≤ |y|} ×ˢ univ ∪ univ ×ˢ {y | t ≤ |y|} := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    by_contra h
    simp only [mem_union, mem_prod, mem_ofPred_eq, mem_univ, and_true, true_and, not_or,
      not_le] at h
    have h2 := abs_abs_correlated_sub_abs_le hs x.1 x.2
    have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg x.1)
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4] at hx h2 h3
      linarith
    · linarith [mul_lt_mul_of_pos_left h.1 h4, mul_lt_mul_of_pos_left h.2 h4]
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / 2) + 2 * Real.exp (-t ^ 2 / 2) := by
        rw [measureReal_prod_prod, measureReal_prod_prod]
        simpa using add_le_add htail htail
    _ = 4 * Real.exp (-t ^ 2 / 2) := by ring

/-- For independent standard Gaussian variables `z` and `G` and `s ^ 2 < 1` the absolute values
`|s z + √(1 - s ^ 2) G|` and `|z|` are almost surely different. -/
theorem ae_abs_correlated_ne_abs (hs : s ^ 2 < 1) :
    ∀ᵐ x ∂(gaussianReal 0 1).prod (gaussianReal 0 1),
      |s * x.1 + √(1 - s ^ 2) * x.2| ≠ |x.1| := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h0 : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs)).ne'
  have hm : MeasurableSet {x : ℝ × ℝ | |s * x.1 + √(1 - s ^ 2) * x.2| ≠ |x.1|} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun z => ?_)
  refine measure_mono_null (t := {(z - s * z) / √(1 - s ^ 2), (-z - s * z) / √(1 - s ^ 2)})
    (fun y hy => ?_) ((toFinite _).measure_zero _)
  have hy' : |s * z + √(1 - s ^ 2) * y| = |z| := by simpa using hy
  rcases abs_eq_abs.1 hy' with h | h
  · exact Or.inl ((eq_div_iff h0).2 (by linarith))
  · exact Or.inr ((eq_div_iff h0).2 (by linarith))

end ProbabilityTheory
