/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Bennett's bound for the moment generating function, in the sharper form

For a centered variable `Y ≤ b` with variance `v`, the function `(e ^ x - x - 1) / x²` is
increasing, so `E exp (t Y) ≤ 1 + v / b² (e ^ (b t) - b t - 1)` for `t ≥ 0`. The bound of Bennett in
Tau Ceti, `MeasureTheory.MemLp.mgf_sub_integral_le_bennett`, has the exponential of the last term in
place of `1 +` this term. Boucheron, Lugosi and Massart state the sharper bound for all real `t`,
and `ProbabilityTheory.one_add_exp_sub_lt_cosh_neg_one` is a counterexample for `t = -1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.15.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-- **Bennett's bound without the last exponential**: a centered variable `Y ≤ b` satisfies
`E exp (t Y) ≤ 1 + Var Y / b² (exp (b t) - b t - 1)` for `t ≥ 0`. -/
theorem mgf_le_one_add_mul_of_le {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {b t : ℝ} (hY : MemLp Y 2 μ) (h0 : ∫ ω, Y ω ∂μ = 0)
    (hb : b ≠ 0) (ht : 0 ≤ t) (hle : ∀ᵐ ω ∂μ, Y ω ≤ b) :
    mgf Y μ t ≤ 1 + Var[Y; μ] / b ^ 2 * (exp (b * t) - b * t - 1) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hYi : Integrable Y μ := hY.integrable one_le_two
  rw [variance_of_integral_eq_zero hY.aestronglyMeasurable.aemeasurable h0]
  have hi : Integrable (fun ω ↦ 1 + t * Y ω + Y ω ^ 2 / b ^ 2 * (exp (b * t) - b * t - 1)) μ :=
    ((integrable_const 1).add (hYi.const_mul t)).add ((hY.integrable_sq.div_const _).mul_const _)
  refine (integral_mono_ae (integrable_exp_mul_of_le t b ht hYi.aemeasurable hle) hi
    (hle.mono fun ω hω ↦ ?_)).trans_eq ?_
  · have h := Real.exp_sub_sub_one_le_div_sq_mul (mul_le_mul_of_nonneg_left hω ht)
      (mul_ne_zero htpos.ne' hb)
    rw [mul_div_mul_left _ _ htpos.ne', div_pow, mul_comm t b] at h
    simp only
    linarith
  · have h1 := integral_add ((integrable_const 1).add (hYi.const_mul t))
      ((hY.integrable_sq.div_const (b ^ 2)).mul_const (exp (b * t) - b * t - 1))
    simp only [Pi.add_apply] at h1
    rw [h1, integral_add (integrable_const 1) (hYi.const_mul t), integral_mul_const,
      integral_div, integral_const_mul, h0]
    simp

/-- The bound `mgf_le_one_add_mul_of_le` is false for `t < 0`: for a fair sign `Y`, `b = 1` and
`t = -1` the left side is `cosh 1`, and the right side is `e⁻¹ + 1`. -/
theorem one_add_exp_sub_lt_cosh_neg_one : 1 + (exp (-1) - (-1) - 1) < cosh (-1) := by
  have h := exp_one_gt_d9
  have h2 : exp (-1) < 0.4 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    norm_num
    linarith
  rw [cosh_eq, neg_neg]
  linarith

end ProbabilityTheory
