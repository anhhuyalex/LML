/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian integrals over a finite product

For `qₐ > 0` and a finite index type `ι`, with `d = card ι`,
`∫ x : ι → ℝ, exp (-∑ₐ (qₐ/2) xₐ²) / √(2π)^d = ∏ₐ qₐ^{-1/2}`. If all `qₐ` are equal to `q`, the
value is `q^{-d/2}`, so its logarithm is `-(d/2) log q`.

* `integral_exp_neg_half_mul_sq_div_sqrt_two_pi`: the one-dimensional case.
* `integral_exp_neg_sum_half_mul_sq_div_sqrt_two_pi_pow`: the product over `ι`.
* `integral_exp_neg_half_mul_sum_sq_div_sqrt_two_pi_pow`: the case of equal precisions.
* `log_integral_exp_neg_half_mul_sum_sq_div_sqrt_two_pi_pow`: the logarithm.

For equal precisions the value also follows from Mathlib's
`GaussianFourier.integral_rexp_neg_mul_sq_norm` on a Euclidean space; the product form is the one
used when the coordinates carry independent factors.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped Real

/-- The one-dimensional Gaussian integral `∫ dx/√(2π) exp(-½ q x²) = q^{-1/2}`. -/
theorem integral_exp_neg_half_mul_sq_div_sqrt_two_pi {q : ℝ} (hq : 0 < q) :
    ∫ x : ℝ, exp (-(q / 2) * x ^ 2) / √(2 * π) = (√q)⁻¹ := by
  rw [integral_div, integral_gaussian]
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [show π / (q / 2) = 2 * π / q by field_simp, Real.sqrt_div h2.le]
  have : 0 < √q := Real.sqrt_pos.2 hq
  have : 0 < √(2 * π) := Real.sqrt_pos.2 h2
  field_simp

/-- The product form, with a precision `q a > 0` for each coordinate:
`∫ ∏ₐ dxₐ/√(2π) exp(-½ ∑ₐ qₐ xₐ²) = ∏ₐ qₐ^{-1/2}` over `ι → ℝ`. -/
theorem integral_exp_neg_sum_half_mul_sq_div_sqrt_two_pi_pow {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ a, 0 < q a) :
    ∫ x : ι → ℝ, exp (∑ a, -(q a / 2) * x a ^ 2) / √(2 * π) ^ Fintype.card ι =
      ∏ a, (√(q a))⁻¹ := by
  simp only [Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
  rw [volume_pi, integral_fintype_prod_eq_prod fun a x => exp (-(q a / 2) * x ^ 2) / √(2 * π)]
  exact Finset.prod_congr rfl fun a _ => integral_exp_neg_half_mul_sq_div_sqrt_two_pi (hq a)

/-- The product form with equal precisions: `∫ ∏ₐ dxₐ/√(2π) exp(-½ q ∑ₐ xₐ²) = q^{-d/2}` over
`ι → ℝ`. -/
theorem integral_exp_neg_half_mul_sum_sq_div_sqrt_two_pi_pow {ι : Type*} [Fintype ι] {q : ℝ}
    (hq : 0 < q) :
    ∫ x : ι → ℝ, exp (-(q / 2) * ∑ a, x a ^ 2) / √(2 * π) ^ Fintype.card ι =
      (√q)⁻¹ ^ Fintype.card ι := by
  simpa [Finset.mul_sum] using
    integral_exp_neg_sum_half_mul_sq_div_sqrt_two_pi_pow fun _ : ι => hq

/-- **The replica integral** `Ψ(q) = log ∫ ∏ₐ dxₐ/√(2π) exp(-½ q ∑ₐ xₐ²) = -(d/2) log q`. -/
theorem log_integral_exp_neg_half_mul_sum_sq_div_sqrt_two_pi_pow {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 0 < q) :
    log (∫ x : ι → ℝ, exp (-(q / 2) * ∑ a, x a ^ 2) / √(2 * π) ^ Fintype.card ι) =
      -(Fintype.card ι / 2) * log q := by
  rw [integral_exp_neg_half_mul_sum_sq_div_sqrt_two_pi_pow hq, Real.log_pow, Real.log_inv,
    Real.log_sqrt hq.le]
  ring
