/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The fixed point of the SK equation is bounded away from zero when `h ≠ 0`

For `β² ≤ b`, every solution `q` of `q = 𝔼 tanh²(β √q z + h)` satisfies
`q ≥ (sinh |2h| / (cosh 2h + e^{2b}))²` (`SpinGlasses.fixedPoint_lower_bound`), which is
positive when `h ≠ 0`.  Talagrand
(proof of Lemma 1.7.6) uses `q > 0` for `h ≠ 0` and says that the constant degenerates as
`h → 0`; here it is explicit and depends only on a bound of `β²`.

The proof symmetrizes `z ↦ -z`: `tanh (h + x) + tanh (h - x) = 2 sinh 2h / (cosh 2h + cosh 2x)`
(`Real.tanh_add_tanh_sub`), uses `𝔼 1/Y ≥ 1/𝔼 Y` (`inv_integral_le_integral_inv`) and
`𝔼 cosh (2 s z) = e^{2 s²}`; then `q = 𝔼 tanh² ≥ (𝔼 tanh)²` (Jensen).

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, proof of Lemma 1.7.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The symmetric form of the Gaussian mean of `tanh`:
`𝔼 tanh (s z + h) = 𝔼 sinh 2h / (cosh 2h + cosh 2sz)`. -/
theorem integral_tanh_affine_eq (s h : ℝ) :
    ∫ z : ℝ, Real.tanh (s * z + h) ∂(gaussianReal 0 1) =
      ∫ z : ℝ, Real.sinh (2 * h) * (Real.cosh (2 * h) + Real.cosh (2 * s * z))⁻¹
        ∂(gaussianReal 0 1) := by
  have hint (t : ℝ) : Integrable (fun z : ℝ => Real.tanh (t * z + h)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun z => (Real.abs_tanh_lt_one _).le)
  have h1 : ∫ z : ℝ, Real.tanh (-s * z + h) ∂(gaussianReal 0 1) =
      ∫ z : ℝ, Real.tanh (s * z + h) ∂(gaussianReal 0 1) := by
    rw [← integral_neg_eq_self _ (gaussianReal 0 1)]
    simp only [neg_mul_neg]
  have h2 : ∫ z : ℝ, 2 * (Real.sinh (2 * h) * (Real.cosh (2 * h) + Real.cosh (2 * s * z))⁻¹)
      ∂(gaussianReal 0 1) =
      ∫ z : ℝ, (Real.tanh (s * z + h) + Real.tanh (-s * z + h)) ∂(gaussianReal 0 1) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h3 := Real.tanh_add_tanh_sub h (s * z)
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc 2 s z] at h3
    dsimp only
    rw [← h3, add_comm (s * z) h, neg_mul, neg_add_eq_sub]
  rw [integral_const_mul, integral_add (hint s) (hint (-s)), h1] at h2
  linarith only [h2]

/-- For `h ≥ 0`, `𝔼 tanh (s z + h) ≥ sinh 2h / (cosh 2h + e^{2s²})`. -/
theorem integral_tanh_affine_lower {s h : ℝ} (hh : 0 ≤ h) :
    Real.sinh (2 * h) / (Real.cosh (2 * h) + Real.exp (2 * s ^ 2)) ≤
      ∫ z : ℝ, Real.tanh (s * z + h) ∂(gaussianReal 0 1) := by
  have hpos (z : ℝ) : 0 < Real.cosh (2 * h) + Real.cosh (2 * s * z) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hexp : ∫ z : ℝ, Real.cosh (2 * s * z) ∂(gaussianReal 0 1) = Real.exp (2 * s ^ 2) := by
    have h1 := integral_cosh_mul_add_gaussianReal (2 * s) 0
    simp only [add_zero, Real.cosh_zero, mul_one] at h1
    rw [h1]
    ring_nf
  have hcosh : Integrable (fun z : ℝ => Real.cosh (2 * s * z)) (gaussianReal 0 1) :=
    .of_integral_ne_zero (hexp ▸ (Real.exp_pos _).ne')
  have hinv : Integrable (fun z : ℝ => (Real.cosh (2 * h) + Real.cosh (2 * s * z))⁻¹)
      (gaussianReal 0 1) :=
    .of_bound (Continuous.inv₀ (by fun_prop) fun z => (hpos z).ne').aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (inv_pos.2 (hpos z)).le]
        exact inv_le_one_of_one_le₀ (by
          linarith only [Real.one_le_cosh (2 * h), Real.cosh_pos (2 * s * z)]))
  have hmean : ∫ z : ℝ, (Real.cosh (2 * h) + Real.cosh (2 * s * z)) ∂(gaussianReal 0 1) =
      Real.cosh (2 * h) + Real.exp (2 * s ^ 2) :=
    (integral_add (integrable_const _) hcosh).trans
      (by rw [hexp, integral_const, probReal_univ, one_smul])
  have hJ := inv_integral_le_integral_inv (ae_of_all (gaussianReal 0 1) hpos) hinv
  rw [integral_tanh_affine_eq, integral_const_mul, div_eq_mul_inv, ← hmean]
  exact mul_le_mul_of_nonneg_left hJ (Real.sinh_nonneg_iff.2 (by positivity))

/-- **The fixed point is bounded away from zero when `h ≠ 0`.**  For `β² ≤ b` and
`q = 𝔼 tanh²(β √q z + h)`, `q ≥ (sinh |2h| / (cosh 2h + e^{2b}))²`; the bound depends on `β` only
through `b`, and it is positive exactly when `h ≠ 0` (for `h = 0` it reads `0 ≤ q`). -/
theorem fixedPoint_lower_bound {β b h q : ℝ} (hβ : β ^ 2 ≤ b)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    (Real.sinh (2 * |h|) / (Real.cosh (2 * h) + Real.exp (2 * b))) ^ 2 ≤ q := by
  have hq := fixedPoint_mem_Icc hfix
  -- `tanh²` is even, so `h` can be replaced by `|h|`
  have hfix' : ∫ z : ℝ, Real.tanh (β * √q * z + |h|) ^ 2 ∂(gaussianReal 0 1) = q := by
    rcases abs_choice h with hh | hh <;> rw [hh]
    · exact hfix
    · rw [integral_comp_mul_add_neg_gaussianReal (f := fun y => Real.tanh y ^ 2)
        (fun y => by simp), hfix]
  have hs : (β * √q) ^ 2 ≤ b := by
    rw [mul_pow, Real.sq_sqrt hq.1]
    exact (mul_le_of_le_one_right (sq_nonneg β) hq.2).trans hβ
  have hsinh : 0 ≤ Real.sinh (2 * |h|) := Real.sinh_nonneg_iff.2 (by positivity)
  have hcosh : Real.cosh (2 * h) = Real.cosh (2 * |h|) := by
    rw [← Real.cosh_abs, abs_mul, abs_two]
  have hJ := sq_integral_le_integral_sq (integrable_tanh_sq_affine (β * √q) |h|)
  rw [hfix'] at hJ
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hJ
  refine le_trans ?_ (integral_tanh_affine_lower (s := β * √q) (abs_nonneg h))
  rw [hcosh]
  gcongr

end SpinGlasses
