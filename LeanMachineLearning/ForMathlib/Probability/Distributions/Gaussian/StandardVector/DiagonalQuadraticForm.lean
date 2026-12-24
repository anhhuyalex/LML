/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance

/-!
# Diagonal quadratic forms in independent standard Gaussian variables

For independent standard Gaussian variables `y_a`, this file has an upper bound for the exponential
moment of `∑ a, (t a y_a² + s a y_a)` and the exact second moment of `∑ a, t a (y_a² - 1)`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Exponential moment of a linear form plus a diagonal quadratic form** in independent standard
Gaussian variables: for `0 ≤ t a ≤ 1 / 4`,
`𝔼 exp (∑ a, (t a y_a² + s a y_a)) ≤ exp (∑ a, (2 t a + s a²))`. -/
theorem integrable_and_integral_exp_sum_mul_sq_add_mul_pi_gaussianReal_le {ι : Type*} [Fintype ι]
    {t : ι → ℝ} (ht0 : ∀ a, 0 ≤ t a) (ht : ∀ a, t a ≤ 1 / 4) (s : ι → ℝ) :
    Integrable (fun y : ι → ℝ => Real.exp (∑ a, (t a * y a ^ 2 + s a * y a)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
    ∫ y : ι → ℝ, Real.exp (∑ a, (t a * y a ^ 2 + s a * y a))
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ Real.exp (∑ a, (2 * t a + s a ^ 2)) := by
  have hlt (a) : t a < 1 / 2 := (ht a).trans_lt (by norm_num)
  simp only [Real.exp_sum]
  refine ⟨Integrable.fintype_prod (f := fun a x => Real.exp (t a * x ^ 2 + s a * x))
    fun a => integrable_exp_mul_sq_add_mul_gaussianReal (hlt a) (s a), ?_⟩
  rw [integral_fintype_prod_eq_prod (fun a x => Real.exp (t a * x ^ 2 + s a * x))]
  refine Finset.prod_le_prod₀ (fun a _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun a _ => ?_
  rw [integral_exp_mul_sq_add_mul_gaussianReal (hlt a)]
  have h0 := ht0 a
  have h1 := ht a
  have hsqrt : (√(1 - 2 * t a))⁻¹ ≤ Real.exp (2 * t a) := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by linarith)) (Real.exp_pos _), ← Real.exp_neg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * -(2 * t a) = -(4 * t a) by push_cast; ring,
      Real.exp_neg]
    refine (inv_anti₀ (by linarith) (Real.add_one_le_exp (4 * t a))).trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  rw [Real.exp_add]
  refine mul_le_mul hsqrt (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (s a)]

/-- **Second moment of a centered diagonal quadratic form** in independent standard Gaussian
variables: `𝔼 (∑ a, t a (y_a² - 1))² = 2 ∑ a, t a ^ 2`. -/
theorem integral_sq_sum_mul_sq_sub_one_pi_gaussianReal {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    ∫ y : ι → ℝ, (∑ a, t a * (y a ^ 2 - 1)) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      2 * ∑ a, t a ^ 2 := by
  rw [integral_sq_sum_mul_sq_sub_one_pi (fun _ => integral_id_gaussianReal)
    (fun _ => integral_sq_gaussianReal_zero_one) (fun _ => memLp_id_gaussianReal 4),
    integral_pow_four_gaussianReal_zero_one, Finset.mul_sum]
  norm_num

end ProbabilityTheory
