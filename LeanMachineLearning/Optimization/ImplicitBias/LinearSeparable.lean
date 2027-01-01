/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.Optimization.ImplicitBias.SmoothedMargin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gradient flow on the exponential loss maximizes the margin of a linear predictor

Let `x i` be finitely many vectors of a Hilbert space (the examples, multiplied by their labels).
Suppose that some `u` with `‖u‖ ≤ 1` has margins `⟪x i, u⟫ ≥ γ > 0`. The exponential loss is
`𝓛 w = ∑ i, exp (-⟪x i, w⟫)`. Gradient flow on `𝓛` from `0` has no limit, but its normalized margin
converges to the maximal one, at the rate `log n / log t`. Gradient flow on `log 𝓛` follows the same
path faster, and has the rate `log n / t`.

The main step is a bound for the length of the path of a gradient flow. If `‖∇F‖ ≥ γ` along the
curve, then `F` decreases by at least `γ` times the distance which the curve moves. This does not
depend on the parametrization of the curve, so it holds for both flows, with `F = log 𝓛`.

* `ConvexOpt.mul_norm_sub_le_sub_of_flow`: the bound `γ * ‖w t - w 0‖ ≤ F (w 0) - F (w t)`.
* `ConvexOpt.ForwardGFTrajectory.add_mul_le`: if `‖∇f‖ ≥ γ`, then `f` decreases along gradient flow
  at least at the rate `γ²`.
* `ConvexOpt.ForwardGFTrajectory.inv_add_mul_le_inv`: if `‖∇f‖ ≥ γ f > 0`, then `1 / f` grows along
  gradient flow at least at the rate `γ²`.
* `ImplicitBias.sum_exp_neg_inner_le_of_forwardGF`: the loss at time `t` is at most
  `n / (1 + n γ² t)`.
* `ImplicitBias.sub_div_log_le_smoothedMargin_of_forwardGF`,
  `ImplicitBias.sub_div_le_smoothedMargin_of_forwardGF_log`: the two margin bounds.
* `ImplicitBias.norm_sub_sq_le_of_margin`: a vector of norm at most one whose margin is close to the
  maximal one is close to the maximum margin vector.
* `ImplicitBias.norm_inv_norm_smul_sub_sq_le_of_forwardGF`: the direction of the gradient flow
  converges to the maximum margin direction.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 10.1, Theorems 10.1 and 10.2.
* Z. Ji and M. Telgarsky, *The implicit bias of gradient descent on nonseparable data*, COLT 2019.
-/

public section

open Finset Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace ConvexOpt

/-- **The distance moved by a gradient flow is controlled by the decrease of the function.** Let `w`
move along `-∇F` with any nonnegative speed factor `a t`, and let `‖∇F (w t)‖ ≥ γ ≥ 0` for
`0 < t < T`. Then `γ * ‖w T - w 0‖ ≤ F (w 0) - F (w T)`. The function `F` is differentiable at the
points `w t`, and `w` is continuous on `[0, T]`. -/
theorem mul_norm_sub_le_sub_of_flow {F : E → ℝ} {w : ℝ → E} {a : ℝ → ℝ} {γ T : ℝ} (hγ0 : 0 ≤ γ)
    (hT : 0 ≤ T) (hw : ContinuousOn w (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ F (w t))
    (hflow : ∀ t ∈ Ioo 0 T, HasDerivAt w (-(a t • gradient F (w t))) t)
    (ha : ∀ t ∈ Ioo 0 T, 0 ≤ a t) (hγ : ∀ t ∈ Ioo 0 T, γ ≤ ‖gradient F (w t)‖) :
    γ * ‖w T - w 0‖ ≤ F (w 0) - F (w T) := by
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t ↦ F (w t)) (-(a t * ‖gradient F (w t)‖ ^ 2)) t := by
    have h := (hF t (Ioo_subset_Icc_self ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
      (hflow t ht)
    rwa [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h
  have key (e : E) : γ * ⟪w T - w 0, e⟫ ≤ ‖e‖ * (F (w 0) - F (w T)) := by
    have hanti : AntitoneOn (fun t ↦ γ * ⟪w t, e⟫ + ‖e‖ * F (w t)) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (((hw.inner continuousOn_const).const_mul γ).add (ContinuousOn.const_mul (fun t ht ↦
          (hF t ht).continuousAt.comp_continuousWithinAt (hw t ht)) ‖e‖))
        (f' := fun t ↦ γ * ⟪-(a t • gradient F (w t)), e⟫ + ‖e‖ * -(a t * ‖gradient F (w t)‖ ^ 2))
        (fun t ht ↦ ?_) fun t ht ↦ ?_
      all_goals rw [interior_Icc] at ht
      · have h := ((hflow t ht).inner ℝ (hasDerivAt_const t e)).const_mul γ
        simp only [inner_zero_right, zero_add] at h
        exact (h.add ((hderiv t ht).const_mul ‖e‖)).hasDerivWithinAt
      · have h₁ : γ * -⟪gradient F (w t), e⟫ ≤ ‖gradient F (w t)‖ * (‖gradient F (w t)‖ * ‖e‖) :=
          (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)) hγ0).trans
            (mul_le_mul_of_nonneg_right (hγ t ht) (by positivity))
        have h₂ := mul_le_mul_of_nonneg_left h₁ (ha t ht)
        rw [inner_neg_left, real_inner_smul_left]
        linarith
    have h := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    simp only [inner_sub_left] at h ⊢
    linarith
  rcases eq_or_ne (w T - w 0) 0 with h0 | h0
  · simp [sub_eq_zero.1 h0]
  · have h := key (w T - w 0)
    rw [real_inner_self_eq_norm_sq, sq, mul_left_comm] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.2 h0)

/-- If `‖∇f‖ ≥ γ ≥ 0` along the gradient flow of `f`, then `f` decreases at least at the rate
`γ²`. -/
theorem ForwardGFTrajectory.add_mul_le {f : E → ℝ} {w₀ : E} {w : ℝ → E} {γ T : ℝ}
    (hw : ForwardGFTrajectory f w₀ w) (hγ0 : 0 ≤ γ) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f (w t))
    (hγ : ∀ t ∈ Ioo 0 T, γ ≤ ‖gradient f (w t)‖) : f (w T) + γ ^ 2 * T ≤ f w₀ := by
  have hanti : AntitoneOn (fun t ↦ f (w t) + γ ^ 2 * t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((hw.continuousOn_comp hf).add (by fun_prop))
      (f' := fun t ↦ -‖gradient f (w t)‖ ^ 2 + γ ^ 2 * 1) (fun t ht ↦ ?_) fun t ht ↦ ?_
    all_goals rw [interior_Icc] at ht
    · exact ((hw.hasDerivAt_comp ht.1 (hf t (Ioo_subset_Icc_self ht))).add
        ((hasDerivAt_id t).const_mul (γ ^ 2))).hasDerivWithinAt
    · linarith [pow_le_pow_left₀ hγ0 (hγ t ht) 2]
  have h := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simpa [hw.init] using h

/-- **The reciprocal of a function along its gradient flow.** If `f > 0` and `‖∇f‖ ≥ γ f` along the
curve, with `γ ≥ 0`, then `1 / f (w t)` grows at least at the rate `γ²`. -/
theorem ForwardGFTrajectory.inv_add_mul_le_inv {f : E → ℝ} {w₀ : E} {w : ℝ → E} {γ T : ℝ}
    (hw : ForwardGFTrajectory f w₀ w) (hγ0 : 0 ≤ γ) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f (w t)) (hpos : ∀ t ∈ Icc 0 T, 0 < f (w t))
    (hγ : ∀ t ∈ Ioo 0 T, γ * f (w t) ≤ ‖gradient f (w t)‖) :
    (f w₀)⁻¹ + γ ^ 2 * T ≤ (f (w T))⁻¹ := by
  have hmono : MonotoneOn (fun t ↦ (f (w t))⁻¹ - γ ^ 2 * t) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (((hw.continuousOn_comp hf).inv₀ fun t ht ↦ (hpos t ht).ne').sub (by fun_prop))
      (f' := fun t ↦ -(-‖gradient f (w t)‖ ^ 2) / f (w t) ^ 2 - γ ^ 2 * 1)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    all_goals rw [interior_Icc] at ht
    · exact (((hw.hasDerivAt_comp ht.1 (hf t (Ioo_subset_Icc_self ht))).inv
        (hpos t (Ioo_subset_Icc_self ht)).ne').sub
          ((hasDerivAt_id t).const_mul (γ ^ 2))).hasDerivWithinAt
    · have h0 := hpos t (Ioo_subset_Icc_self ht)
      simp only [neg_neg, mul_one, sub_nonneg]
      rw [le_div_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hγ t ht) 2
  have h := hmono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [hw.init, mul_zero, sub_zero] at h
  linarith

end ConvexOpt

namespace ImplicitBias

open ConvexOpt

variable {ι : Type*} [Fintype ι] {x : ι → E} {u : E} {w : ℝ → E} {γ R t : ℝ}

/-- The gradient of the exponential loss `w ↦ ∑ i, exp (-⟪x i, w⟫)`. -/
theorem hasGradientAt_sum_exp_neg_inner (x : ι → E) (w : E) :
    HasGradientAt (fun w ↦ ∑ i, Real.exp (-⟪x i, w⟫)) (-∑ i, Real.exp (-⟪x i, w⟫) • x i) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (HasFDerivAt.fun_sum fun i _ ↦
    ((innerSL ℝ (x i)).hasFDerivAt.neg.exp : HasFDerivAt (fun w ↦ Real.exp (-⟪x i, w⟫)) _ w)
    ).congr_fderiv ?_
  ext v
  simp

/-- The gradient of the logarithm of the exponential loss. -/
theorem hasGradientAt_log_sum_exp_neg_inner [Nonempty ι] (x : ι → E) (w : E) :
    HasGradientAt (fun w ↦ Real.log (∑ i, Real.exp (-⟪x i, w⟫)))
      ((∑ i, Real.exp (-⟪x i, w⟫))⁻¹ • -∑ i, Real.exp (-⟪x i, w⟫) • x i) w := by
  have hpos : 0 < ∑ i, Real.exp (-⟪x i, w⟫) := sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_sum_exp_neg_inner x w).hasFDerivAt.log hpos.ne'

omit [CompleteSpace E] in
/-- **The gradient of the exponential loss is large for separable data.** If `‖u‖ ≤ 1` and
`⟪x i, u⟫ ≥ γ` for every `i`, then the norm of the gradient is at least `γ` times the loss. -/
theorem mul_sum_exp_neg_inner_le_norm (hu : ‖u‖ ≤ 1) (hγ : ∀ i, γ ≤ ⟪x i, u⟫) (w : E) :
    γ * ∑ i, Real.exp (-⟪x i, w⟫) ≤ ‖-∑ i, Real.exp (-⟪x i, w⟫) • x i‖ := by
  calc γ * ∑ i, Real.exp (-⟪x i, w⟫) ≤ ⟪∑ i, Real.exp (-⟪x i, w⟫) • x i, u⟫ := by
        rw [sum_inner, mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        rw [real_inner_smul_left, mul_comm]
        exact mul_le_mul_of_nonneg_left (hγ i) (Real.exp_pos _).le
    _ ≤ ‖∑ i, Real.exp (-⟪x i, w⟫) • x i‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ ‖-∑ i, Real.exp (-⟪x i, w⟫) • x i‖ := by
        rw [norm_neg]
        exact mul_le_of_le_one_right (norm_nonneg _) hu

variable [Nonempty ι]

/-- The norm of the gradient of the logarithm of the exponential loss is at least `γ`, if `‖u‖ ≤ 1`
and `⟪x i, u⟫ ≥ γ` for every `i`. -/
theorem le_norm_gradient_log_sum_exp_neg_inner (hu : ‖u‖ ≤ 1) (hγ : ∀ i, γ ≤ ⟪x i, u⟫) (w : E) :
    γ ≤ ‖gradient (fun w ↦ Real.log (∑ i, Real.exp (-⟪x i, w⟫))) w‖ := by
  have hpos : 0 < ∑ i, Real.exp (-⟪x i, w⟫) := sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  rw [(hasGradientAt_log_sum_exp_neg_inner x w).gradient, norm_smul, norm_inv,
    Real.norm_of_nonneg hpos.le]
  exact (le_inv_mul_iff₀' hpos).2 (mul_sum_exp_neg_inner_le_norm hu hγ w)

/-- **The loss of gradient flow on separable data.** Along the gradient flow of the exponential loss
from `0`, the loss of `n` examples at time `t ≥ 0` is at most `n / (1 + n γ² t)`, if `‖u‖ ≤ 1` and
`⟪x i, u⟫ ≥ γ ≥ 0` for every `i`. -/
theorem sum_exp_neg_inner_le_of_forwardGF (hu : ‖u‖ ≤ 1) (hγ0 : 0 ≤ γ) (hγ : ∀ i, γ ≤ ⟪x i, u⟫)
    (hw : ForwardGFTrajectory (fun w ↦ ∑ i, Real.exp (-⟪x i, w⟫)) 0 w) (ht : 0 ≤ t) :
    ∑ i, Real.exp (-⟪x i, w t⟫) ≤ Fintype.card ι / (1 + Fintype.card ι * γ ^ 2 * t) := by
  have hpos (w : E) : 0 < ∑ i, Real.exp (-⟪x i, w⟫) :=
    sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h := hw.inv_add_mul_le_inv hγ0 ht
    (fun s _ ↦ (hasGradientAt_sum_exp_neg_inner x (w s)).differentiableAt) (fun s _ ↦ hpos _)
    fun s _ ↦ by
      rw [(hasGradientAt_sum_exp_neg_inner x (w s)).gradient]
      exact mul_sum_exp_neg_inner_le_norm hu hγ (w s)
  simp only [inner_zero_right, neg_zero, Real.exp_zero, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at h
  refine (le_inv_comm₀ (by positivity) (hpos _)).1 h |>.trans_eq ?_
  field_simp

/-- **The loss of gradient flow on separable data, with a logarithm.** In the situation of
`sum_exp_neg_inner_le_of_forwardGF`, the loss at time `t` is at most
`(1 + log (2 n γ² t)) / (2 γ² t)`, if `2 n γ² t ≥ 1`. -/
theorem sum_exp_neg_inner_le_log_div_of_forwardGF (hu : ‖u‖ ≤ 1) (hγ0 : 0 < γ)
    (hγ : ∀ i, γ ≤ ⟪x i, u⟫)
    (hw : ForwardGFTrajectory (fun w ↦ ∑ i, Real.exp (-⟪x i, w⟫)) 0 w)
    (ht : 1 ≤ 2 * Fintype.card ι * γ ^ 2 * t) :
    ∑ i, Real.exp (-⟪x i, w t⟫) ≤
      (1 + Real.log (2 * Fintype.card ι * γ ^ 2 * t)) / (2 * γ ^ 2 * t) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have ht0 : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans_le ht) (by positivity)
  refine (sum_exp_neg_inner_le_of_forwardGF hu hγ0.le hγ hw ht0.le).trans ?_
  set a := 2 * Fintype.card ι * γ ^ 2 * t with ha
  have ha0 : 0 < a := zero_lt_one.trans_le ht
  have hlog : 1 - a⁻¹ ≤ Real.log a := Real.one_sub_inv_le_log_of_pos ha0
  have hinv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc Fintype.card ι * (2 * γ ^ 2 * t) = a := by rw [ha]; ring
    _ ≤ (2 - a⁻¹) * (1 + a / 2) := by
      have : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0.ne'
      linarith
    _ ≤ (1 + Real.log a) * (1 + a / 2) := by gcongr; linarith
    _ = (1 + Real.log a) * (1 + Fintype.card ι * γ ^ 2 * t) := by rw [ha]; ring

omit [CompleteSpace E] in
/-- **The norm of the weights is bounded below by the decrease of the loss.** If `‖x i‖ ≤ R`, then
`log n - log (∑ i, exp (-⟪x i, w⟫)) ≤ R * ‖w‖` for `n` examples. -/
theorem log_card_sub_log_sum_exp_neg_inner_le (hR : ∀ i, ‖x i‖ ≤ R) (w : E) :
    Real.log (Fintype.card ι) - Real.log (∑ i, Real.exp (-⟪x i, w⟫)) ≤ R * ‖w‖ := by
  have h : Fintype.card ι * Real.exp (-(R * ‖w‖)) ≤ ∑ i, Real.exp (-⟪x i, w⟫) := by
    simpa using card_nsmul_le_sum univ (fun i ↦ Real.exp (-⟪x i, w⟫)) _ fun i _ ↦
      Real.exp_le_exp.2 (neg_le_neg ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hR i) (norm_nonneg w))))
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by simp) (Real.exp_pos _).ne', Real.log_exp] at h'
  linarith

omit [CompleteSpace E] in
/-- **From a lower bound of the norm to a lower bound of the smoothed margin.** Suppose that
`γ * ‖w‖ ≤ log n - log (∑ i, exp (-⟪x i, w⟫))`, as along a gradient flow from `0`, and that the
right side is at least `s > 0`. If `‖x i‖ ≤ R`, then the smoothed margin of `w` is at least
`γ - R log n / s`. -/
theorem sub_div_le_smoothedMargin {w : E} {s : ℝ} (hR : ∀ i, ‖x i‖ ≤ R) (hs : 0 < s)
    (h : γ * ‖w‖ ≤ Real.log (Fintype.card ι) - Real.log (∑ i, Real.exp (-⟪x i, w⟫)))
    (hsw : s ≤ Real.log (Fintype.card ι) - Real.log (∑ i, Real.exp (-⟪x i, w⟫))) :
    γ - R * Real.log (Fintype.card ι) / s ≤ -Real.log (∑ i, Real.exp (-⟪x i, w⟫)) / ‖w‖ := by
  have hRw := hsw.trans (log_card_sub_log_sum_exp_neg_inner_le hR w)
  have hw : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne fun h0 ↦ by
    rw [← h0, mul_zero] at hRw
    linarith
  have hlog : Real.log (Fintype.card ι) / ‖w‖ ≤ R * Real.log (Fintype.card ι) / s := by
    rw [div_le_div_iff₀ hw hs]
    linarith [mul_le_mul_of_nonneg_left hRw (Real.log_natCast_nonneg (Fintype.card ι))]
  rw [le_div_iff₀ hw, sub_mul]
  have := (div_le_iff₀ hw).1 hlog
  linarith

/-- **Gradient flow on the exponential loss maximizes the margin.** Let `‖u‖ ≤ 1`,
`⟪x i, u⟫ ≥ γ > 0` and `‖x i‖ ≤ R` for the `n` examples. Along the gradient flow of the exponential
loss from `0`, the smoothed margin at time `t > 0` is at least `γ - R log n / log (1 + n γ² t)`. -/
theorem sub_div_log_le_smoothedMargin_of_forwardGF (hu : ‖u‖ ≤ 1) (hγ0 : 0 < γ)
    (hγ : ∀ i, γ ≤ ⟪x i, u⟫) (hR : ∀ i, ‖x i‖ ≤ R)
    (hw : ForwardGFTrajectory (fun w ↦ ∑ i, Real.exp (-⟪x i, w⟫)) 0 w) (ht : 0 < t) :
    γ - R * Real.log (Fintype.card ι) / Real.log (1 + Fintype.card ι * γ ^ 2 * t) ≤
      -Real.log (∑ i, Real.exp (-⟪x i, w t⟫)) / ‖w t‖ := by
  have hpos (w : E) : 0 < ∑ i, Real.exp (-⟪x i, w⟫) :=
    sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hnt : 0 < Fintype.card ι * γ ^ 2 * t := by positivity
  refine sub_div_le_smoothedMargin hR (Real.log_pos (by linarith)) ?_ ?_
  · have h := mul_norm_sub_le_sub_of_flow (F := fun w ↦ Real.log (∑ i, Real.exp (-⟪x i, w⟫)))
      (a := fun s ↦ ∑ i, Real.exp (-⟪x i, w s⟫)) hγ0.le ht.le
      (hw.continuousOn.mono Icc_subset_Ici_self)
      (fun s _ ↦ (hasGradientAt_log_sum_exp_neg_inner x (w s)).differentiableAt) (fun s hs ↦ ?_)
      (fun s _ ↦ (hpos _).le) fun s _ ↦ le_norm_gradient_log_sum_exp_neg_inner hu hγ (w s)
    · simpa [hw.init] using h
    · rw [(hasGradientAt_log_sum_exp_neg_inner x (w s)).gradient, smul_inv_smul₀ (hpos _).ne',
        ← (hasGradientAt_sum_exp_neg_inner x (w s)).gradient]
      exact hw.ode s hs.1
  · have h := Real.log_le_log (hpos _) (sum_exp_neg_inner_le_of_forwardGF hu hγ0.le hγ hw ht.le)
    rw [Real.log_div hn.ne' (by positivity)] at h
    linarith

/-- **Gradient flow on the logarithm of the exponential loss maximizes the margin faster.** Let
`‖u‖ ≤ 1`, `⟪x i, u⟫ ≥ γ > 0` and `‖x i‖ ≤ R` for the `n` examples. Along the gradient flow of the
logarithm of the exponential loss from `0`, the smoothed margin at time `t > 0` is at least
`γ - R log n / (γ² t)`. -/
theorem sub_div_le_smoothedMargin_of_forwardGF_log (hu : ‖u‖ ≤ 1) (hγ0 : 0 < γ)
    (hγ : ∀ i, γ ≤ ⟪x i, u⟫) (hR : ∀ i, ‖x i‖ ≤ R)
    (hw : ForwardGFTrajectory (fun w ↦ Real.log (∑ i, Real.exp (-⟪x i, w⟫))) 0 w) (ht : 0 < t) :
    γ - R * Real.log (Fintype.card ι) / (γ ^ 2 * t) ≤
      -Real.log (∑ i, Real.exp (-⟪x i, w t⟫)) / ‖w t‖ := by
  have hdiff (s : ℝ) := (hasGradientAt_log_sum_exp_neg_inner x (w s)).differentiableAt
  refine sub_div_le_smoothedMargin hR (by positivity) ?_ ?_
  · have h := mul_norm_sub_le_sub_of_flow (F := fun w ↦ Real.log (∑ i, Real.exp (-⟪x i, w⟫)))
      (a := fun _ ↦ 1) hγ0.le ht.le (hw.continuousOn.mono Icc_subset_Ici_self) (fun s _ ↦ hdiff s)
      (fun s hs ↦ by simpa only [one_smul] using hw.ode s hs.1) (fun _ _ ↦ zero_le_one)
      fun s _ ↦ le_norm_gradient_log_sum_exp_neg_inner hu hγ (w s)
    simpa [hw.init] using h
  · have h := hw.add_mul_le hγ0.le ht.le (fun s _ ↦ hdiff s)
      fun s _ ↦ le_norm_gradient_log_sum_exp_neg_inner hu hγ (w s)
    simp only [inner_zero_right, neg_zero, Real.exp_zero, sum_const, card_univ, nsmul_eq_mul,
      mul_one] at h
    linarith

omit [CompleteSpace E] [Fintype ι] [Nonempty ι] in
/-- **A nearly maximal margin determines the direction.** Let `‖u‖ ≤ 1` and `⟪x i, u⟫ ≥ γ > 0` for
every `i`, and let `γ` be the maximal margin: every `v` has `⟪x i, v⟫ ≤ γ * ‖v‖` for some `i`. If
`‖v‖ ≤ 1` and `⟪x i, v⟫ ≥ γ - ε` for every `i`, then `‖v - u‖² ≤ 4 ε / γ`. In particular the maximum
margin vector is unique. -/
theorem norm_sub_sq_le_of_margin {v : E} {ε : ℝ} (hγ0 : 0 < γ) (hu : ‖u‖ ≤ 1)
    (hγ : ∀ i, γ ≤ ⟪x i, u⟫) (hmax : ∀ v, ∃ i, ⟪x i, v⟫ ≤ γ * ‖v‖) (hv : ‖v‖ ≤ 1)
    (hε : ∀ i, γ - ε ≤ ⟪x i, v⟫) : ‖v - u‖ ^ 2 ≤ 4 * ε / γ := by
  obtain ⟨i, hi⟩ := hmax (v + u)
  rw [inner_add_right] at hi
  have h₁ : 2 * γ - ε ≤ γ * ‖v + u‖ := by linarith [hγ i, hε i]
  have h₂ := parallelogram_law_with_norm ℝ v u
  have h₃ : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have h₄ : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  rw [le_div_iff₀ hγ0]
  have h₅ : γ * 4 * (‖v + u‖ - 1) ≤ γ * ‖v + u‖ ^ 2 := by
    nlinarith [mul_nonneg hγ0.le (sq_nonneg (‖v + u‖ - 2))]
  nlinarith

/-- **The direction of gradient flow converges to the maximum margin direction.** Let `‖u‖ ≤ 1`,
`⟪x i, u⟫ ≥ γ > 0` and `‖x i‖ ≤ R` for the `n` examples, and let `γ` be the maximal margin: every
`v` has `⟪x i, v⟫ ≤ γ * ‖v‖` for some `i`. Along the gradient flow of the exponential loss from `0`,
the squared distance of `w t / ‖w t‖` from `u` is at most `4 R log n / (γ log (1 + n γ² t))`. -/
theorem norm_inv_norm_smul_sub_sq_le_of_forwardGF (hu : ‖u‖ ≤ 1) (hγ0 : 0 < γ)
    (hγ : ∀ i, γ ≤ ⟪x i, u⟫) (hmax : ∀ v, ∃ i, ⟪x i, v⟫ ≤ γ * ‖v‖) (hR : ∀ i, ‖x i‖ ≤ R)
    (hw : ForwardGFTrajectory (fun w ↦ ∑ i, Real.exp (-⟪x i, w⟫)) 0 w) (ht : 0 < t) :
    ‖‖w t‖⁻¹ • w t - u‖ ^ 2 ≤ 4 * (R * Real.log (Fintype.card ι) /
      Real.log (1 + Fintype.card ι * γ ^ 2 * t)) / γ := by
  refine norm_sub_sq_le_of_margin hγ0 hu hγ hmax ?_ fun i ↦ ?_
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  · refine (sub_div_log_le_smoothedMargin_of_forwardGF hu hγ0 hγ hR hw ht).trans ?_
    rw [real_inner_smul_right, ← div_eq_inv_mul]
    gcongr
    exact neg_log_sum_exp_neg_le (fun i ↦ ⟪x i, w t⟫) i

end ImplicitBias
