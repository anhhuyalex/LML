/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.Optimization.ImplicitBias.LinearSeparable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gradient flow for equal examples

If all `n` examples are the same unit vector `e`, the gradient flows of the exponential loss and of
its logarithm from `0` are `log (1 + n t) • e` and `t • e`. The maximal margin is `1`. For these
flows the bounds of the file `Optimization/ImplicitBias/LinearSeparable.lean` hold with equality:

* the loss at time `t` is `n / (1 + n t)`;
* the smoothed margin is `1 - log n / log (1 + n t)` for the flow of the loss;
* the smoothed margin is `1 - log n / t` for the flow of its logarithm.

So these bounds are sharp, and every larger lower bound of the smoothed margin is false. The printed
bounds of the lecture notes of Telgarsky are larger at small times. This gives the counterexamples
at the end of the file.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 10.1, Theorems 10.1 and 10.2.
-/

public section

open ConvexOpt Set
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  [Nonempty ι] {e : E} {t : ℝ}

omit [Nonempty ι] in
/-- The exponential loss of equal examples. -/
private theorem sum_exp_neg_inner_smul (he : ‖e‖ = 1) (s : ℝ) :
    ∑ _i : ι, Real.exp (-⟪e, s • e⟫) = Fintype.card ι * Real.exp (-s) := by
  simp [real_inner_smul_right, he]

omit [Nonempty ι] in
/-- The exponential loss of `n` equal examples along its gradient flow is `n / (1 + n t)`. -/
theorem sum_exp_neg_inner_log_smul (he : ‖e‖ = 1) (ht : 0 ≤ t) :
    ∑ _i : ι, Real.exp (-⟪e, Real.log (1 + Fintype.card ι * t) • e⟫) =
      Fintype.card ι / (1 + Fintype.card ι * t) := by
  rw [sum_exp_neg_inner_smul he, Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]

/-- The smoothed margin of `n` equal examples along the gradient flow of the exponential loss is
`1 - log n / log (1 + n t)`. -/
theorem smoothedMargin_log_smul (he : ‖e‖ = 1) (ht : 0 < t) :
    -Real.log (∑ _i : ι, Real.exp (-⟪e, Real.log (1 + Fintype.card ι * t) • e⟫)) /
      ‖Real.log (1 + Fintype.card ι * t) • e‖ =
        1 - Real.log (Fintype.card ι) / Real.log (1 + Fintype.card ι * t) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlog : 0 < Real.log (1 + Fintype.card ι * t) := Real.log_pos (by linarith [mul_pos hn ht])
  have hnorm : ‖Real.log (1 + Fintype.card ι * t) • e‖ = Real.log (1 + Fintype.card ι * t) := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hlog.le]
  rw [sum_exp_neg_inner_log_smul he ht.le, Real.log_div hn.ne' (by positivity), hnorm]
  field_simp
  ring

/-- The smoothed margin of `n` equal examples along the gradient flow of the logarithm of the
exponential loss is `1 - log n / t`. -/
theorem smoothedMargin_smul (he : ‖e‖ = 1) (ht : 0 < t) :
    -Real.log (∑ _i : ι, Real.exp (-⟪e, t • e⟫)) / ‖t • e‖ =
      1 - Real.log (Fintype.card ι) / t := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hnorm : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
  rw [sum_exp_neg_inner_smul he, Real.log_mul hn (Real.exp_ne_zero _), Real.log_exp, hnorm]
  field_simp
  ring

variable [CompleteSpace E]

omit [Nonempty ι] in
/-- **The gradient flow of the exponential loss of `n` equal examples** from `0` is
`log (1 + n t) • e`. -/
theorem forwardGFTrajectory_log_smul (he : ‖e‖ = 1) :
    ForwardGFTrajectory (fun w ↦ ∑ _i : ι, Real.exp (-⟪e, w⟫)) 0
      (fun t ↦ Real.log (1 + Fintype.card ι * t) • e) where
  init := by simp
  continuousOn := by
    refine ContinuousOn.smul (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_) continuousOn_const
    have := mem_Ici.1 ht
    positivity
  ode t ht := by
    have h : HasDerivAt (fun t : ℝ ↦ 1 + Fintype.card ι * t) (Fintype.card ι) t := by
      simpa using ((hasDerivAt_id t).const_mul (Fintype.card ι : ℝ)).const_add 1
    convert (h.log (by positivity)).smul_const e using 1
    rw [(hasGradientAt_sum_exp_neg_inner (fun _ : ι ↦ e) _).gradient, neg_neg, ← Finset.sum_smul,
      sum_exp_neg_inner_log_smul he ht.le]

/-- **The gradient flow of the logarithm of the exponential loss of equal examples** from `0` is
`t • e`. -/
theorem forwardGFTrajectory_smul (e : E) :
    ForwardGFTrajectory (fun w ↦ Real.log (∑ _i : ι, Real.exp (-⟪e, w⟫))) 0 (fun t ↦ t • e) where
  init := zero_smul ℝ e
  continuousOn := by fun_prop
  ode t _ := by
    have hpos : 0 < ∑ _i : ι, Real.exp (-⟪e, t • e⟫) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [(hasGradientAt_log_sum_exp_neg_inner (fun _ : ι ↦ e) _).gradient, ← Finset.sum_smul,
      smul_neg, inv_smul_smul₀ hpos.ne']
    simpa using (hasDerivAt_id t).smul_const e

/-- **The loss is not at most `(1 + log (2 n γ² t)) / (2 γ² t)` at all times.** For one example and
`γ = 1`, this bound is `0` at the time `t = 1 / (2 e)`, but the loss is positive. -/
theorem exists_forwardGF_log_div_lt_sum_exp :
    ∃ w : ℝ → ℝ, ForwardGFTrajectory (fun w ↦ ∑ _i : Fin 1, Real.exp (-⟪(1 : ℝ), w⟫)) 0 w ∧
      ∃ t > 0, (1 + Real.log (2 * t)) / (2 * t) < ∑ _i : Fin 1, Real.exp (-⟪(1 : ℝ), w t⟫) := by
  refine ⟨_, forwardGFTrajectory_log_smul norm_one, (2 * Real.exp 1)⁻¹, by positivity, ?_⟩
  have h : 2 * (2 * Real.exp 1)⁻¹ = Real.exp (-1) := by
    rw [Real.exp_neg]
    field_simp
  rw [h, Real.log_exp, add_neg_cancel, zero_div]
  positivity

/-- **The smoothed margin is not at least
`γ - log n / (log (2 n γ² t) - 2 log (1 + log (2 n γ² t)))` at all times with `2 n γ² t > 1`.** For
two equal examples and `γ = 1`, this fails at the time `t = e / 4`, where the denominator is
negative. -/
theorem exists_forwardGF_smoothedMargin_lt :
    ∃ w : ℝ → ℝ, ForwardGFTrajectory (fun w ↦ ∑ _i : Fin 2, Real.exp (-⟪(1 : ℝ), w⟫)) 0 w ∧
      ∃ t : ℝ, 1 < 4 * t ∧ -Real.log (∑ _i : Fin 2, Real.exp (-⟪(1 : ℝ), w t⟫)) / ‖w t‖ <
        1 - Real.log 2 / (Real.log (4 * t) - 2 * Real.log (1 + Real.log (4 * t))) := by
  refine ⟨_, forwardGFTrajectory_log_smul norm_one, Real.exp 1 / 4, ?_, ?_⟩
  · linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog2 := Real.log_two_gt_d9
  have h : 0 < Real.log (1 + 2 * (Real.exp 1 / 4)) := Real.log_pos (by linarith [Real.exp_pos 1])
  rw [smoothedMargin_log_smul norm_one (by positivity), mul_div_cancel₀ _ four_ne_zero]
  simp only [Real.log_exp, one_add_one_eq_two, Fintype.card_fin, Nat.cast_ofNat]
  have h1 : Real.log 2 / (1 - 2 * Real.log 2) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (by linarith)
  have h2 : 0 < Real.log 2 / Real.log (1 + 2 * (Real.exp 1 / 4)) := div_pos (by linarith) h
  linarith

/-- **The smoothed margin is not at least `γ - log n / (γ² t - log n)` at all times**, along the
gradient flow of the logarithm of the exponential loss. For two equal examples and `γ = 1`, this
fails at all times `0 < t < log 2`. -/
theorem exists_forwardGF_log_smoothedMargin_lt :
    ∃ w : ℝ → ℝ,
      ForwardGFTrajectory (fun w ↦ Real.log (∑ _i : Fin 2, Real.exp (-⟪(1 : ℝ), w⟫))) 0 w ∧
      ∀ t ∈ Ioo 0 (Real.log 2), -Real.log (∑ _i : Fin 2, Real.exp (-⟪(1 : ℝ), w t⟫)) / ‖w t‖ <
        1 - Real.log 2 / (t - Real.log 2) := by
  refine ⟨_, forwardGFTrajectory_smul 1, fun t ht ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [smoothedMargin_smul norm_one ht.1, Fintype.card_fin, Nat.cast_ofNat]
  linarith [div_pos hlog2 ht.1, div_neg_of_pos_of_neg hlog2 (sub_neg.2 ht.2)]

end ImplicitBias
