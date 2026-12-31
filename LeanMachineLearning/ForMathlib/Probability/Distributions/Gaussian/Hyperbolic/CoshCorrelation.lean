/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The mean of a product of two hyperbolic cosines of correlated Gaussian variables

Let `U` and `V` be jointly Gaussian with mean `0`, variance `1` and covariance `r`, for example
`U = z` and `V = r z + √(1 - r²) z'` with independent standard Gaussian variables `z` and `z'`. Then
`𝔼 cosh (β U) cosh (β V) = exp (β²) cosh (β² r)`.

## Main results

* `ProbabilityTheory.integrable_and_integral_cosh_mul_add_mul_gaussianReal_prod`:
  `𝔼 cosh (s z + t z') = exp ((s² + t²) / 2)`.
* `ProbabilityTheory.integrable_and_integral_cosh_mul_cosh_gaussianReal_prod`: the product of two
  hyperbolic cosines.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- The mean of `cosh (s z + t z')` for independent standard Gaussian variables is
`exp ((s² + t²) / 2)`. -/
theorem integrable_and_integral_cosh_mul_add_mul_gaussianReal_prod (s t : ℝ) :
    Integrable (fun z : ℝ × ℝ => Real.cosh (s * z.1 + t * z.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    ∫ z, Real.cosh (s * z.1 + t * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      Real.exp ((s ^ 2 + t ^ 2) / 2) := by
  have h (s : ℝ) : ∫ y, Real.exp (s * y) ∂gaussianReal 0 1 = Real.exp (s ^ 2 / 2) := by
    simpa [mgf] using mgf_gaussianReal (p := gaussianReal 0 1) (X := id) HasLaw.id s
  have hi (s t : ℝ) : Integrable (fun z : ℝ × ℝ => Real.exp (s * z.1 + t * z.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [Real.exp_add] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s).mul_prod
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
  have hv (s t : ℝ) : ∫ z : ℝ × ℝ, Real.exp (s * z.1 + t * z.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = Real.exp ((s ^ 2 + t ^ 2) / 2) := by
    simp only [Real.exp_add]
    rw [integral_prod_mul (fun y => Real.exp (s * y)) fun y => Real.exp (t * y), add_div,
      Real.exp_add]
    simp only [h]
  have e (z : ℝ × ℝ) : Real.cosh (s * z.1 + t * z.2) =
      (Real.exp (s * z.1 + t * z.2) + Real.exp (-s * z.1 + -t * z.2)) / 2 := by
    rw [Real.cosh_eq]; congr 3; ring
  simp only [e]
  refine ⟨((hi s t).add (hi (-s) (-t))).div_const 2, ?_⟩
  rw [integral_div, integral_add (hi s t) (hi (-s) (-t))]
  simp only [hv, neg_sq, add_self_div_two]

/-- **The mean of `cosh (β U) cosh (β V)`** for a standard Gaussian pair `U = z`,
`V = r z + √(1 - r²) z'` with covariance `r ∈ [-1, 1]` is `exp (β²) cosh (β² r)`. -/
theorem integrable_and_integral_cosh_mul_cosh_gaussianReal_prod (β : ℝ) {r : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun z : ℝ × ℝ => Real.cosh (β * z.1) *
      Real.cosh (β * (r * z.1 + √(1 - r ^ 2) * z.2)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    ∫ z, Real.cosh (β * z.1) * Real.cosh (β * (r * z.1 + √(1 - r ^ 2) * z.2))
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        Real.exp (β ^ 2) * Real.cosh (β ^ 2 * r) := by
  have hs : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one r).2 (abs_le.2 hr)))
  have e (z : ℝ × ℝ) : Real.cosh (β * z.1) * Real.cosh (β * (r * z.1 + √(1 - r ^ 2) * z.2)) =
      (Real.cosh (β * (1 + r) * z.1 + β * √(1 - r ^ 2) * z.2) +
        Real.cosh (β * (1 - r) * z.1 + -(β * √(1 - r ^ 2)) * z.2)) / 2 := by
    rw [show β * (1 + r) * z.1 + β * √(1 - r ^ 2) * z.2 =
        β * z.1 + β * (r * z.1 + √(1 - r ^ 2) * z.2) by ring,
      show β * (1 - r) * z.1 + -(β * √(1 - r ^ 2)) * z.2 =
        β * z.1 - β * (r * z.1 + √(1 - r ^ 2) * z.2) by ring, Real.cosh_add, Real.cosh_sub]
    ring
  obtain ⟨h1, h1'⟩ := integrable_and_integral_cosh_mul_add_mul_gaussianReal_prod
    (β * (1 + r)) (β * √(1 - r ^ 2))
  obtain ⟨h2, h2'⟩ := integrable_and_integral_cosh_mul_add_mul_gaussianReal_prod
    (β * (1 - r)) (-(β * √(1 - r ^ 2)))
  simp only [e]
  refine ⟨(h1.add h2).div_const 2, ?_⟩
  have e1 : ((β * (1 + r)) ^ 2 + (β * √(1 - r ^ 2)) ^ 2) / 2 = β ^ 2 + β ^ 2 * r := by
    rw [mul_pow β (√(1 - r ^ 2)), hs]; ring
  have e2 : ((β * (1 - r)) ^ 2 + (-(β * √(1 - r ^ 2))) ^ 2) / 2 = β ^ 2 + -(β ^ 2 * r) := by
    rw [neg_sq, mul_pow β (√(1 - r ^ 2)), hs]; ring
  rw [e1, Real.exp_add] at h1'
  rw [e2, Real.exp_add] at h2'
  rw [integral_div, integral_add h1 h2, h1', h2']
  rw [Real.cosh_eq]
  ring

end ProbabilityTheory
