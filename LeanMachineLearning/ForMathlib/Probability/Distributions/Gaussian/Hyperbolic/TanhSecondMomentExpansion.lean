/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LazarevicInequality
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# An upper bound of the mean of `tanh²` for a small variance

For a standard Gaussian variable `z` the mean `𝔼 tanh² (z √r)` is `r - 2 r² + O(r³)` for `r → 0`.
This file proves an explicit upper bound with this expansion. The proof integrates the inequality
`tanh² x ≤ 3 x² / (3 + 2 x²)`. The quotient on the right side is expanded at the point where the
denominator has the mean value of `3 + 2 r z²`, so the bound is good for all `r ≤ 1`.

A consequence is that `𝔼 tanh² (z √r) < q` for all `r ≤ q + 5 q² / 4`. In the replica-symmetric
equations of a mean-field model this excludes solutions `(q, r)` with `q > 0`.

## Main results

* `ProbabilityTheory.integral_tanh_sq_sqrt_le_quartic`: the explicit upper bound.
* `ProbabilityTheory.integral_tanh_sq_sqrt_lt_of_le`: the bound `𝔼 tanh² (z √r) < q`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **An upper bound of `𝔼 tanh² (z √r)` to the fourth order.** Let `u = r / (1 + 3 r / 2)`. Then
`𝔼 tanh² (z √r) ≤ u - u² / 2 + 35 u³ / 12 + 31 u⁴ / 32`. The first two terms give the exact
expansion `r - 2 r² + O(r³)`. -/
theorem integral_tanh_sq_sqrt_le_quartic {r : ℝ} (hr : 0 ≤ r) {u : ℝ}
    (hu : u * (1 + 3 / 2 * r) = r) :
    ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ≤
      u - u ^ 2 / 2 + 35 / 12 * u ^ 3 + 31 / 32 * u ^ 4 := by
  have hs : 0 < 1 + 3 / 2 * r := by positivity
  have hv : (1 - 3 / 2 * u) * (1 + 3 / 2 * r) = 1 := by linear_combination (-3 / 2) * hu
  have hv0 : 0 < 1 - 3 / 2 * u := pos_of_mul_pos_left (by rw [hv]; exact one_pos) hs.le
  -- the expansion of `1 / (1 + 2 r z² / 3)` at the value `1 + 3 r / 2` of the denominator
  have key (z : ℝ) : Real.tanh (z * √r) ^ 2 ≤ 3 / 2 * (1 - (1 - 3 / 2 * u) *
      (1 + u * (3 / 2 - 2 / 3 * z ^ 2) + (u * (3 / 2 - 2 / 3 * z ^ 2)) ^ 2 +
        (u * (3 / 2 - 2 / 3 * z ^ 2)) ^ 3)) := by
    have h := Real.tanh_sq_mul_three_add_le (z * √r)
    rw [mul_pow, Real.sq_sqrt hr] at h
    have hur : u = r * (1 - 3 / 2 * u) := by linear_combination hu
    generalize Real.tanh (z * √r) ^ 2 = T at h ⊢
    set δ := u * (3 / 2 - 2 / 3 * z ^ 2)
    have h1 : 1 - δ = (1 - 3 / 2 * u) * (1 + 2 / 3 * (z ^ 2 * r)) := by
      simp only [δ]; linear_combination (2 / 3 * z ^ 2) * hur
    have h2 : 0 < 1 + 2 / 3 * (z ^ 2 * r) := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    have h3 : 3 / 2 * (1 - (1 - 3 / 2 * u) * (1 + δ + δ ^ 2 + δ ^ 3)) *
        (1 + 2 / 3 * (z ^ 2 * r)) = z ^ 2 * r + 3 / 2 * δ ^ 4 := by
      linear_combination (3 / 2 * (1 + δ + δ ^ 2 + δ ^ 3)) * h1
    rw [h3]
    have : 0 ≤ δ ^ 4 := by positivity
    linarith
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := integral_sq_gaussianReal_zero_one
  have h4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := integral_pow_four_gaussianReal_zero_one
  have h6 : ∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1 = 15 := by
    rw [integral_pow_add_two_gaussianReal 4, h4]; norm_num
  have hi (k : ℕ) (c : ℝ) := (TauCeti.integrable_pow_gaussianReal 0 1 k).const_mul c
  have e (z : ℝ) : 3 / 2 * (1 - (1 - 3 / 2 * u) *
      (1 + u * (3 / 2 - 2 / 3 * z ^ 2) + (u * (3 / 2 - 2 / 3 * z ^ 2)) ^ 2 +
        (u * (3 / 2 - 2 / 3 * z ^ 2)) ^ 3)) =
      3 / 2 * (1 - (1 - 3 / 2 * u) * (1 + 3 / 2 * u + 9 / 4 * u ^ 2 + 27 / 8 * u ^ 3)) +
        (1 - 3 / 2 * u) * (u + 3 * u ^ 2 + 27 / 4 * u ^ 3) * z ^ 2 +
        (1 - 3 / 2 * u) * (-(2 / 3) * u ^ 2 - 3 * u ^ 3) * z ^ 4 +
        (1 - 3 / 2 * u) * (4 / 9 * u ^ 3) * z ^ 6 := by ring
  simp only [e] at key
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((((integrable_const _).add (hi 2 _)).add (hi 4 _)).add (hi 6 _)) (ae_of_all _ key)).trans_eq ?_
  rw [integral_add' (((integrable_const _).add (hi 2 _)).add (hi 4 _)) (hi 6 _),
    integral_add' ((integrable_const _).add (hi 2 _)) (hi 4 _),
    integral_add' (integrable_const _) (hi 2 _)]
  simp only [integral_const, integral_const_mul, probReal_univ, one_smul, h2, h4, h6]
  ring

/-- **The first replica-symmetric equation has no solution with a small `r`:** if `q > 0` and
`0 ≤ r ≤ q + 5 q² / 4`, then `𝔼 tanh² (z √r) < q`. The constant `5 / 4` is not optimal. By
the expansion `𝔼 tanh² (z √r) = r - 2 r² + O(r³)`, the statement fails for small `q` if `5 / 4` is
replaced by a number larger than `2`. -/
theorem integral_tanh_sq_sqrt_lt_of_le {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (h : r ≤ q + 5 / 4 * q ^ 2) :
    ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 < q := by
  set p := q + 5 / 4 * q ^ 2 with hp
  have hp0 : 0 < p := by positivity
  refine (strictMonoOn_integral_tanh_sq_sqrt.monotoneOn hr hp0.le h).trans_lt ?_
  have hs : 0 < 1 + 3 / 2 * p := by positivity
  refine (integral_tanh_sq_sqrt_le_quartic hp0.le (u := p / (1 + 3 / 2 * p))
    (div_mul_cancel₀ _ hs.ne')).trans_lt ?_
  rw [← sub_pos]
  have e : q - (p / (1 + 3 / 2 * p) - (p / (1 + 3 / 2 * p)) ^ 2 / 2 +
      35 / 12 * (p / (1 + 3 / 2 * p)) ^ 3 + 31 / 32 * (p / (1 + 3 / 2 * p)) ^ 4) =
      q ^ 2 * (3 / 4 + 17 / 6 * q + 89 / 32 * q ^ 2 + 17 / 32 * q ^ 3 + 1115 / 768 * q ^ 4 +
        7425 / 512 * q ^ 5 + 172125 / 8192 * q ^ 6 + 50625 / 4096 * q ^ 7) /
          (1 + 3 / 2 * p) ^ 4 := by
    field_simp
    rw [hp]
    ring
  rw [e]
  positivity

end ProbabilityTheory
