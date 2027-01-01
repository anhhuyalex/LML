/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# The noncentral chi-squared law is sub-gamma

The sum of the squares of independent normal variables with variance one has the noncentral
chi-squared law with `k` degrees of freedom and noncentrality `l`, where `l` is the sum of the
squared means. Its mean is `k + l`. This file bounds the exponential moments of the centered law on
the right.

## Main results

* `TauCeti.Probability.hasSubgammaMGF_sub_noncentralChiSquaredMeasure`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.15.
-/

public section

open MeasureTheory ProbabilityTheory
open Real
open scoped NNReal

namespace TauCeti.Probability

/-- **The noncentral chi-squared law is sub-gamma** with the variance factor `2 k + 4 l` and the
scale factor `2`, where `k` is the number of degrees of freedom and `l` the noncentrality. The mean
is `k + l`, so the variance factor is twice the mean plus `2 l`. It equals the variance. -/
theorem hasSubgammaMGF_sub_noncentralChiSquaredMeasure (k l : ℝ≥0) :
    TauCeti.HasSubgammaMGF (fun x ↦ x - (k + l : ℝ)) (2 * k + 4 * l) 2
      (noncentralChiSquaredMeasure k l) := by
  have := isProbabilityMeasure_noncentralChiSquaredMeasure k.coe_nonneg l
  have hs (t x : ℝ) : exp (t * (x - (k + l))) =
      exp (t * x) * exp (-(t * (k + l))) := by
    rw [← exp_add]; ring_nf
  refine ⟨fun t _ ht ↦ ?_, fun t ht0 ht ↦ ?_⟩ <;> push_cast at ht
  · simp only [hs]
    exact (integrable_exp_mul_noncentralChiSquaredMeasure l
      (by linarith)).mul_const _
  have hb : 0 < 1 - 2 * t := by linarith
  have h1 := cgf_id_noncentralChiSquaredMeasure k.coe_nonneg l
    (t := t) (by linarith)
  have hpos : 0 < mgf id (noncentralChiSquaredMeasure k l) t :=
    mgf_pos (integrable_exp_mul_noncentralChiSquaredMeasure l (by linarith))
  -- `-log b ≤ (b⁻¹ - b) / 2` is `x ≤ sinh x` at `x = -log b ≥ 0`.
  have h2 : -log (1 - 2 * t) ≤ ((1 - 2 * t)⁻¹ - (1 - 2 * t)) / 2 := by
    have h := self_le_sinh_iff.2 (neg_nonneg.2 (log_nonpos hb.le (by linarith)))
    rwa [← log_inv, sinh_log (inv_pos.2 hb), inv_inv, log_inv] at h
  rw [mgf]
  simp only [hs, integral_mul_const]
  have h3 : ∫ x, exp (t * x) ∂noncentralChiSquaredMeasure k l =
      exp (-(k / 2) * log (1 - 2 * t) + l * t / (1 - 2 * t)) := by
    rw [← h1, cgf, exp_log hpos]; rfl
  rw [h3, ← exp_add, exp_le_exp]
  push_cast
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k / 2)
  have h5 : (2 * k + 4 * l : ℝ) * t ^ 2 / (2 * (1 - 2 * t)) =
      k / 2 * (((1 - 2 * t)⁻¹ - (1 - 2 * t)) / 2) + l * t / (1 - 2 * t) - t * (k + l) := by
    field
  rw [h5]
  linarith

end TauCeti.Probability
