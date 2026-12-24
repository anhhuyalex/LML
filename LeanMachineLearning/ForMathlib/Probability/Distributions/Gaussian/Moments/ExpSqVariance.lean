/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq

/-!
# The exponential of a Gaussian square, for any variance

For `g ~ 𝒩(0, v)` and `l v < 1 / 2`,
`𝔼 exp (l g² + c g) = (1 - 2 l v)^{-1/2} exp (c² v / (2 (1 - 2 l v)))`
(`integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero`): the case `v = 1` is in
`ExpSq.lean`, and the general case is its image under `x ↦ √v x`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **Gaussian integral of the exponential of a quadratic**, for variance `v`:
`𝔼 exp (l g² + c g) = (1 - 2 l v)^{-1/2} exp (c² v / (2 (1 - 2 l v)))` for `g ~ 𝒩(0, v)` and
`l v < 1 / 2`. -/
theorem integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero {v : ℝ≥0} {l : ℝ}
    (hlv : l * v < 1 / 2) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (l * x ^ 2 + c * x)) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (l * x ^ 2 + c * x) ∂(gaussianReal 0 v) =
        (Real.sqrt (1 - 2 * (l * v)))⁻¹ *
          Real.exp (c ^ 2 * v / (2 * (1 - 2 * (l * v)))) := by
  have hmap : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v :=
    (gaussianReal_zero_eq_map_sqrt_mul v).symm
  have hm : AEMeasurable (fun x : ℝ => Real.sqrt v * x) (gaussianReal 0 1) :=
    (measurable_id.const_mul _).aemeasurable
  have hg : Continuous fun x : ℝ => Real.exp (l * x ^ 2 + c * x) := by fun_prop
  have e : (fun x => Real.exp (l * (Real.sqrt v * x) ^ 2 + c * (Real.sqrt v * x))) =
      fun x => Real.exp ((l * v) * x ^ 2 + (c * Real.sqrt v) * x) := by
    funext x
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
    ring_nf
  rw [← hmap, integrable_map_measure hg.aestronglyMeasurable hm,
    integral_map hm hg.aestronglyMeasurable]
  change Integrable (fun x => Real.exp (l * (Real.sqrt v * x) ^ 2 + c * (Real.sqrt v * x)))
      (gaussianReal 0 1) ∧
    ∫ x, Real.exp (l * (Real.sqrt v * x) ^ 2 + c * (Real.sqrt v * x)) ∂(gaussianReal 0 1) = _
  rw [e]
  refine ⟨integrable_exp_mul_sq_add_mul_gaussianReal hlv _, ?_⟩
  rw [integral_exp_mul_sq_add_mul_gaussianReal hlv, mul_pow, Real.sq_sqrt v.coe_nonneg]

end ProbabilityTheory
