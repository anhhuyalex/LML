/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rescaling a standard Gaussian integral

`integral_gaussianReal_eq_sqrt_mul_integral` turns an expectation under the standard Gaussian law
into a Lebesgue integral after the substitution `t = √a z`, for functions with values in any real
Banach space. This is the change of variable in Talagrand's proof of Lemma 4.1.2 (Section 4.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Substitution `t = √a z` in a standard Gaussian integral**, for a function with values in any
real Banach space. -/
theorem integral_gaussianReal_eq_sqrt_mul_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : 0 < a) (F : ℝ → E) :
    ∫ x, F x ∂gaussianReal 0 1 =
      √(a / (2 * Real.pi)) • ∫ z, Real.exp (-(a * z ^ 2 / 2)) • F (√a * z) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hcomp := Measure.integral_comp_mul_left (fun x => gaussianPDFReal 0 1 x • F x) (√a)
  rw [abs_of_pos (inv_pos.2 hsa)] at hcomp
  have h1 : ∫ x, gaussianPDFReal 0 1 x • F x =
      √a • ∫ x, gaussianPDFReal 0 1 (√a * x) • F (√a * x) := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ hsa.ne', one_smul]
  rw [h1, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_smul]
  have h2 : (√a * z) ^ 2 = a * z ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  rw [h2, Real.sqrt_div ha.le, div_eq_mul_inv]
  congr 1
  rw [show -(a * z ^ 2) * (2 : ℝ)⁻¹ = -(a * z ^ 2 / 2) by ring]
  ring
