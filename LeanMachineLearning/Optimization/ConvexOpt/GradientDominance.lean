/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.CurveLength
import LeanMachineLearning.ForMathlib.Topology.Order.ContinuousInduction
import LeanMachineLearning.Optimization.ConvexOpt.StrongConvexity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gradient flow under lower bounds for the gradient

Lower bounds for `‖∇f‖` along a gradient flow give rates for `f` and bounds for the distance which
the flow moves. Convexity is not needed.

* `ConvexOpt.mul_norm_sub_le_sub_of_flow`: if `‖∇F‖ ≥ γ`, then `F` decreases by at least `γ` times
  the distance, for every parametrization of the flow.
* `ConvexOpt.ForwardGFTrajectory.add_mul_le`: if `‖∇f‖ ≥ γ`, then `f` decreases at least at the
  rate `γ²`.
* `ConvexOpt.ForwardGFTrajectory.inv_add_mul_le_inv`: if `‖∇f‖ ≥ γ f > 0`, then `1 / f` grows at
  least at the rate `γ²`.
* `ConvexOpt.sqrt_mul_norm_sub_le_of_flow`: under the Polyak–Łojasiewicz inequality
  `c (f - f⋆) ≤ ‖∇f‖²`, the distance is at most `2 √((f(w₀) - f⋆) / c)`.
* `ConvexOpt.ForwardGFTrajectory.norm_sub_le_and_sub_le_of_ball`: it is enough that the inequality
  holds in a ball around `w₀` whose radius is larger than this distance. The flow stays in the ball,
  and `f - f⋆` decays exponentially.
* `ConvexOpt.ForwardGFTrajectory.exists_tendsto_of_ball`: in this case the flow converges to a point
  with the value `f⋆`.

## References

* S. Oymak and M. Soltanolkotabi, *Overparameterized nonlinear learning: gradient descent takes the
  shortest path?*, ICML 2019.
* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 8.1 and Theorems 10.1, 10.2.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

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
  have h := norm_sub_le_sub_of_hasDerivAt (w := fun t ↦ γ • w t) (Ψ := fun t ↦ F (w t))
    (Ψ' := fun t ↦ -(a t * ‖gradient F (w t)‖ ^ 2)) hT (hw.const_smul γ)
    (fun t ht ↦ (hF t ht).continuousAt.comp_continuousWithinAt (hw t ht))
    (fun t ht ↦ (hflow t ht).const_smul γ) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rwa [← smul_sub, norm_smul, Real.norm_of_nonneg hγ0] at h
  · have h := (hF t (Ioo_subset_Icc_self ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
      (hflow t ht)
    rwa [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h
  · simp only [norm_smul, norm_neg, neg_neg, Real.norm_of_nonneg hγ0,
      Real.norm_of_nonneg (ha t ht)]
    calc γ * (a t * ‖gradient F (w t)‖)
        ≤ ‖gradient F (w t)‖ * (a t * ‖gradient F (w t)‖) :=
          mul_le_mul_of_nonneg_right (hγ t ht) (mul_nonneg (ha t ht) (norm_nonneg _))
      _ = a t * ‖gradient F (w t)‖ ^ 2 := by ring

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

variable {f : E → ℝ} {w₀ : E} {w : ℝ → E} {a b c r t fstar : ℝ}

/-- **The distance moved by a gradient flow under the Polyak–Łojasiewicz inequality.** Let
`w' = -∇f(w)` in `(a, b)`, and let `f⋆ ≤ f` and `c * (f - f⋆) ≤ ‖∇f‖ ^ 2` at the points of the
curve. Then `√c * ‖w b - w a‖ ≤ 2 * (√(f (w a) - f⋆) - √(f (w b) - f⋆))`. -/
theorem sqrt_mul_norm_sub_le_of_flow (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f (w t))
    (hflow : ∀ t ∈ Ioo a b, HasDerivAt w (-gradient f (w t)) t)
    (hlb : ∀ t ∈ Icc a b, fstar ≤ f (w t))
    (hpl : ∀ t ∈ Ioo a b, c * (f (w t) - fstar) ≤ ‖gradient f (w t)‖ ^ 2) :
    √c * ‖w b - w a‖ ≤ 2 * (√(f (w a) - fstar) - √(f (w b) - fstar)) := by
  refine sqrt_mul_norm_sub_le_of_dissipation (D := fun t ↦ f (w t) - fstar)
    (D' := fun t ↦ -‖gradient f (w t)‖ ^ 2) hab hw
    (ContinuousOn.sub (fun t ht ↦ (hf t ht).continuousAt.comp_continuousWithinAt (hw t ht))
      continuousOn_const) hflow (fun t ht ↦ ?_) (fun t ht ↦ sub_nonneg.2 (hlb t ht))
    (fun t _ ↦ by rw [norm_neg]) fun t ht ↦ by simpa only [norm_neg] using hpl t ht
  have h := (hf t (Ioo_subset_Icc_self ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
    (hflow t ht)
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq] at h
  exact h.sub_const fstar

namespace ForwardGFTrajectory

/-- **Gradient flow under a local Polyak–Łojasiewicz inequality.** Let `f` be differentiable with
`f⋆ ≤ f` and `c * (f - f⋆) ≤ ‖∇f‖ ^ 2` in the closed ball of radius `r` around `w₀`, where `c > 0`.
If `2 * √((f w₀ - f⋆) / c) < r`, then the gradient flow from `w₀` never moves farther than the left
side, and `f (w t) - f⋆ ≤ (f w₀ - f⋆) * exp (-c * t)` for all `t ≥ 0`. -/
theorem norm_sub_le_and_sub_le_of_ball (hw : ForwardGFTrajectory f w₀ w) (hc : 0 < c)
    (hr : 2 * √((f w₀ - fstar) / c) < r)
    (hf : ∀ x, ‖x - w₀‖ ≤ r → DifferentiableAt ℝ f x) (hlb : ∀ x, ‖x - w₀‖ ≤ r → fstar ≤ f x)
    (hpl : ∀ x, ‖x - w₀‖ ≤ r → c * (f x - fstar) ≤ ‖gradient f x‖ ^ 2) (ht : 0 ≤ t) :
    ‖w t - w₀‖ ≤ 2 * √((f w₀ - fstar) / c) ∧
      f (w t) - fstar ≤ (f w₀ - fstar) * Real.exp (-c * t) := by
  have hr0 : 0 ≤ r := (by positivity : (0 : ℝ) ≤ 2 * √((f w₀ - fstar) / c)).trans hr.le
  have hdist (s : ℝ) (hs : 0 ≤ s) : ‖w s - w₀‖ ≤ 2 * √((f w₀ - fstar) / c) := by
    refine le_of_forall_bootstrap (d := fun t ↦ ‖w t - w₀‖)
      ((hw.continuousOn.sub continuousOn_const).norm.mono Icc_subset_Ici_self) hr hs
      (by simpa [hw.init] using hr0) (fun T hT hball ↦ ?_) s (right_mem_Icc.2 hs)
    have h := sqrt_mul_norm_sub_le_of_flow (c := c) hT.1 (hw.continuousOn.mono Icc_subset_Ici_self)
      (fun t ht ↦ hf _ (hball t ht)) (fun t ht ↦ hw.ode t ht.1) (fun t ht ↦ hlb _ (hball t ht))
      fun t ht ↦ hpl _ (hball t (Ioo_subset_Icc_self ht))
    rw [hw.init] at h
    rw [Real.sqrt_div' _ hc.le, mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hc)]
    linarith [Real.sqrt_nonneg (f (w T) - fstar)]
  have hball (s : ℝ) (hs : 0 ≤ s) : ‖w s - w₀‖ ≤ r := (hdist s hs).trans hr.le
  exact ⟨hdist t ht, gf_obj_convergence_of_mul_sub_le_norm_gradient_sq hw
    (fun s hs ↦ hf _ (hball s hs)) (fun s hs ↦ hpl _ (hball s hs.le)) ht⟩

/-- **Gradient flow converges to a minimizer under a local Polyak–Łojasiewicz inequality.** Let `f`
be differentiable with `f⋆ ≤ f` and `c * (f - f⋆) ≤ ‖∇f‖ ^ 2` in the closed ball of radius `r`
around `w₀`, where `c > 0`. If `2 * √((f w₀ - f⋆) / c) < r`, then the gradient flow from `w₀`
converges to some `z` with `f z = f⋆` and `‖z - w₀‖ ≤ 2 * √((f w₀ - f⋆) / c)`. -/
theorem exists_tendsto_of_ball (hw : ForwardGFTrajectory f w₀ w) (hc : 0 < c)
    (hr : 2 * √((f w₀ - fstar) / c) < r)
    (hf : ∀ x, ‖x - w₀‖ ≤ r → DifferentiableAt ℝ f x) (hlb : ∀ x, ‖x - w₀‖ ≤ r → fstar ≤ f x)
    (hpl : ∀ x, ‖x - w₀‖ ≤ r → c * (f x - fstar) ≤ ‖gradient f x‖ ^ 2) :
    ∃ z, Tendsto w atTop (𝓝 z) ∧ f z = fstar ∧ ‖z - w₀‖ ≤ 2 * √((f w₀ - fstar) / c) := by
  have h (t : ℝ) (ht : 0 ≤ t) := hw.norm_sub_le_and_sub_le_of_ball hc hr hf hlb hpl ht
  have hball (t : ℝ) (ht : 0 ≤ t) : ‖w t - w₀‖ ≤ r := (h t ht).1.trans hr.le
  have hlim : Tendsto (fun t ↦ (f w₀ - fstar) * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul (f w₀ - fstar)
  have hval : Tendsto (fun t ↦ f (w t) - fstar) atTop (𝓝 0) :=
    squeeze_zero' (eventually_atTop.2 ⟨0, fun t ht ↦ sub_nonneg.2 (hlb _ (hball t ht))⟩)
      (eventually_atTop.2 ⟨0, fun t ht ↦ (h t ht).2⟩) hlim
  have hcauchy : CauchySeq fun t : ℝ ↦ w (max t 0) := by
    refine cauchySeq_of_le_tendsto_0' (fun t ↦ 2 * √(f (w (max t 0)) - fstar) / √c)
      (fun s t hst ↦ ?_) ?_
    · have hs : 0 ≤ max s 0 := le_max_right _ _
      have hsub : Icc (max s 0) (max t 0) ⊆ Ici 0 := fun u hu ↦ hs.trans hu.1
      have hd := sqrt_mul_norm_sub_le_of_flow (c := c) (max_le_max_right 0 hst)
        (hw.continuousOn.mono hsub) (fun u hu ↦ hf _ (hball u (hsub hu)))
        (fun u hu ↦ hw.ode u (hs.trans_lt hu.1)) (fun u hu ↦ hlb _ (hball u (hsub hu)))
        fun u hu ↦ hpl _ (hball u (hs.trans hu.1.le))
      rw [dist_comm, dist_eq_norm, le_div_iff₀ (Real.sqrt_pos.2 hc)]
      linarith [Real.sqrt_nonneg (f (w (max t 0)) - fstar)]
    · have hmax : Tendsto (fun t : ℝ ↦ max t 0) atTop atTop :=
        tendsto_atTop_mono (fun t ↦ le_max_left t 0) tendsto_id
      simpa using ((hval.comp hmax).sqrt.const_mul 2).div_const √c
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwz : Tendsto w atTop (𝓝 z) :=
    hz.congr' (eventually_atTop.2 ⟨0, fun t ht ↦ by rw [max_eq_left ht]⟩)
  have hzd : ‖z - w₀‖ ≤ 2 * √((f w₀ - fstar) / c) :=
    le_of_tendsto (hwz.sub_const w₀).norm (eventually_atTop.2 ⟨0, fun t ht ↦ (h t ht).1⟩)
  have hfz := ((hf z (hzd.trans hr.le)).continuousAt.tendsto.comp hwz).sub_const fstar
  exact ⟨z, hwz, sub_eq_zero.1 (tendsto_nhds_unique hfz hval), hzd⟩

end ForwardGFTrajectory

end ConvexOpt
