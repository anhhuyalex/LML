/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.HermiteCorrelation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance

/-!
# Means of products of functions of two correlated Gaussian variables

Let `X` and `Y` be standard Gaussian variables with the correlation `r`, and let `f` and `g` be
square integrable for the standard Gaussian law. Then `𝔼 f(X) g(Y)` is a continuous function of
`r ∈ [-1, 1]`, also if `f` and `g` are discontinuous. The end points `r = ±1` are included.

By the Hermite expansion the mean is the power series `∑ n, aₙ bₙ rⁿ / n!`, where `aₙ` and `bₙ` are
the Hermite coefficients. It converges absolutely for `|r| ≤ 1`, because `∑ n, aₙ² / n!` and
`∑ n, bₙ² / n!` are finite.

## Main results

* `ProbabilityTheory.continuousOn_integral_mul_gaussianReal_correlated`: the continuity.
* `ProbabilityTheory.integral_sub_mul_sub_gaussianReal_correlated`: the mean for the centered
  functions.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **The mean of `f(X) g(Y)` is continuous in the correlation** `r ∈ [-1, 1]` of the standard
Gaussian variables `X` and `Y`, for square integrable functions `f` and `g`. The pair is written as
`X = z.1` and `Y = r z.1 + √(1 - r²) z.2` for independent `z.1` and `z.2`. -/
theorem continuousOn_integral_mul_gaussianReal_correlated {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    ContinuousOn (fun r : ℝ => ∫ z : ℝ × ℝ, f z.1 * g (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) (Icc (-1) 1) := by
  have hsum := ((hasSum_integral_mul_gaussianReal_correlated hf hf (ρ := 1) (σ := 0)
    (by norm_num)).summable.add (hasSum_integral_mul_gaussianReal_correlated hg hg (ρ := 1) (σ := 0)
      (by norm_num)).summable).div_const 2
  have hr (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) := (hasSum_integral_mul_gaussianReal_correlated hf hg
    (ρ := r) (σ := √(1 - r ^ 2)) (by
      rw [Real.sq_sqrt (sub_nonneg.2 (sq_le_one_iff_abs_le_one r |>.2 (abs_le.2 hr)))]
      ring)).tsum_eq
  refine (continuousOn_tsum (fun n => ?_) hsum fun n r hr => ?_).congr fun r h => (hr r h).symm
  · fun_prop
  set a := ∫ z, (Polynomial.aeval z) (Polynomial.hermite n) * f z ∂gaussianReal 0 1
  set b := ∫ z, (Polynomial.aeval z) (Polynomial.hermite n) * g z ∂gaussianReal 0 1
  have h1 : |r ^ n| ≤ 1 := (abs_pow r n).trans_le (pow_le_one₀ (abs_nonneg r) (abs_le.2 hr))
  have h2 : |a * b| ≤ (a * a + b * b) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), abs_mul_abs_self a, abs_mul_abs_self b]
  rw [Real.norm_eq_abs, mul_assoc]
  simp only [abs_div, abs_mul (r ^ n), Nat.abs_cast]
  calc |r ^ n| * |a * b| / n.factorial ≤ (a * a + b * b) / 2 / n.factorial :=
        div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) h1).trans h2)
          (Nat.cast_nonneg _)
    _ = (1 ^ n * a * a / n.factorial + 1 ^ n * b * b / n.factorial) / 2 := by
        rw [one_pow]
        ring

/-- **The covariance of `f(X)` and `g(Y)`** for standard Gaussian variables `X` and `Y` with the
correlation `r ∈ [-1, 1]` and square integrable functions `f` and `g` with the means `a` and `b`:
if `f` and `g` are centered, then the mean of the product decreases by `a b`. -/
theorem integral_sub_mul_sub_gaussianReal_correlated {f g : ℝ → ℝ} {a b r : ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (hr : r ∈ Icc (-1 : ℝ) 1) (ha : ∫ x, f x ∂gaussianReal 0 1 = a)
    (hb : ∫ x, g x ∂gaussianReal 0 1 = b) :
    ∫ z : ℝ × ℝ, (f z.1 - a) * (g (r * z.1 + √(1 - r ^ 2) * z.2) - b)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      (∫ z : ℝ × ℝ, f z.1 * g (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) - a * b := by
  have hr2 : 0 ≤ 1 - r ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one r).2 (abs_le.2 hr))
  have h1 : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := measurePreserving_fst
  have h2 : MeasurePreserving (fun z : ℝ × ℝ => r * z.1 + √(1 - r ^ 2) * z.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
    ⟨by fun_prop, by
      rw [map_mul_add_mul_prod_gaussianReal (c := 1) (by rw [Real.sq_sqrt hr2]; ring)]
      simp⟩
  have e1 : ∫ z : ℝ × ℝ, f z.1 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = a :=
    (integral_map h1.aemeasurable (h1.map_eq.symm ▸ hf.aestronglyMeasurable)).symm.trans
      (by rw [h1.map_eq, ha])
  have e2 : ∫ z : ℝ × ℝ, g (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = b :=
    (integral_map h2.aemeasurable (h2.map_eq.symm ▸ hg.aestronglyMeasurable)).symm.trans
      (by rw [h2.map_eq, hb])
  have h := covariance_eq_sub (hf.comp_measurePreserving h1) (hg.comp_measurePreserving h2)
  simpa only [covariance, Function.comp_apply, Pi.mul_apply, e1, e2] using h

end ProbabilityTheory
