/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Moments.RandomWeightedSum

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
  have hp := integrable_pow_gaussianReal 0 1
  have hm : MemLp (fun x : ℝ => x ^ 2 - 1) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (((hp 4).sub ((hp 2).const_mul 2)).add (integrable_const 1)).congr
      (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h0 : ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
    rw [integral_sub (hp 2) (integrable_const _), integral_sq_gaussianReal_zero_one]; simp
  have hv : ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have e : ∀ x : ℝ, (x ^ 2 - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := fun x => by ring
    simp only [e]
    rw [integral_add (by exact (hp 4).sub ((hp 2).const_mul 2)) (integrable_const _),
      integral_sub (hp 4) ((hp 2).const_mul 2), integral_const_mul,
      integral_sq_gaussianReal_zero_one, integral_pow_four_gaussianReal_zero_one]
    norm_num
  have hmp (a : ι) := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a
  have hind : iIndepFun (fun (a : ι) (y : ι → ℝ) => y a ^ 2 - 1)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun (_ : ι) (x : ℝ) => x ^ 2 - 1) fun _ => by fun_prop
  have hmean (a : ι) : ∫ y : ι → ℝ, (y a ^ 2 - 1) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 :=
    (integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := a)
      (f := fun x : ℝ => x ^ 2 - 1) (by fun_prop)).trans h0
  have hvar (a : ι) : Var[fun y : ι → ℝ => y a ^ 2 - 1;
      Measure.pi fun _ : ι => gaussianReal 0 1] = 2 := by
    rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) (hmean a)]
    exact (integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := a)
      (f := fun x : ℝ => (x ^ 2 - 1) ^ 2) (by fun_prop)).trans hv
  rw [integral_sq_sum_mul_eq (fun a b h => hind.indepFun h)
    (fun a => hm.comp_measurePreserving (hmp a))]
  simp only [hvar, hmean, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, ← Finset.sum_mul]
  exact mul_comm _ _

end ProbabilityTheory
