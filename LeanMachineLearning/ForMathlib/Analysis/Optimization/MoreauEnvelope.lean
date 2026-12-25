/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Derivative
public import TauCeti.Analysis.Optimization.FISTA.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Convex
public import TauCeti.Analysis.Optimization.ProximalMap.Basic

/-!
# The derivatives of the Moreau envelope

For a closed proper convex function `g` on a real Hilbert space, the Moreau envelope
`x ↦ inf_u (g u + ‖u - x‖² / (2τ))`, Tau Ceti's `moreauYosida g τ`, is attained at the proximal
point `prox g τ x`. It is differentiable in `x`, with gradient `(x - prox g τ x) / τ`, and in the
step `τ`, with derivative `-‖x - prox g τ x‖² / (2τ²)`.

The derivative in the step is Tau Ceti's `hasDerivAt_toReal_moreauYosida`, which asks the distance
to the minimizer to be continuous in the step; here this is proved from convexity.

## Main results

* `TauCeti.ClosedProperConvex.continuousOn_prox_step`: the proximal point is continuous in the
  step.
* `TauCeti.ClosedProperConvex.hasGradientAt_toReal_moreauYosida`: the gradient of the envelope.
* `TauCeti.ClosedProperConvex.hasDerivAt_toReal_moreauYosida_step`: the derivative in the step.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., 2017, Proposition 12.30.

The rates of gradient descent and of FISTA for smooth convex objectives (Mei, STAT 260, Lecture 19)
are Tau Ceti's `gradientDescent_convex_rate` and `fista_rate_of_descent`, imported here.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace NNReal ENNReal

namespace TauCeti.ClosedProperConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {g : E → EReal} {τ : ℝ}

/-- The proximal inequality in real numbers, at two proximal points. -/
private theorem toReal_add_le (hg : ClosedProperConvex g) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : E) :
    (g (prox g s y)).toReal +
        (‖prox g s y - y‖ ^ 2 + ‖prox g t x - prox g s y‖ ^ 2) / (2 * s) ≤
      (g (prox g t x)).toReal + ‖prox g t x - y‖ ^ 2 / (2 * s) := by
  have h := apply_prox_add_le hg hs y (prox g t x)
  rw [← EReal.coe_toReal (apply_prox_ne_top hg hs y) (hg.ne_bot _),
    ← EReal.coe_toReal (apply_prox_ne_top hg ht x) (hg.ne_bot _)] at h
  exact_mod_cast h

/-- The envelope is attained at the proximal point. -/
private theorem moreauYosida_eq_prox (hg : ClosedProperConvex g) (hτ : 0 < τ) (x : E) :
    moreauYosida g τ.toNNReal x =
      (((g (prox g τ x)).toReal + ‖prox g τ x - x‖ ^ 2 / (2 * τ) : ℝ) : EReal) := by
  have hmem : prox g τ x ∈ moreauYosidaResolvent g τ.toNNReal x := by
    rw [moreauYosidaResolvent_eq_prox hg hτ]
    exact mem_singleton _
  rw [← (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hmem).2, EReal.coe_add,
    EReal.coe_toReal (apply_prox_ne_top hg hτ x) (hg.ne_bot _),
    coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hτ), Real.coe_toNNReal τ hτ.le,
    dist_eq_norm_sub']

/-- The distance of the proximal point to its argument increases with the step. -/
private theorem monotoneOn_norm_prox_sub (hg : ClosedProperConvex g) (x : E) :
    MonotoneOn (fun τ => ‖prox g τ x - x‖ ^ 2) (Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  have h1 := toReal_add_le hg hs ht x x
  have h2 := toReal_add_le hg ht hs x x
  have h3 : (2 * t)⁻¹ < (2 * s)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
  simp only [add_div, div_eq_mul_inv (‖_‖ ^ 2)] at h1 h2
  have h4 := mul_nonneg (sq_nonneg ‖prox g t x - prox g s x‖) (inv_nonneg.2 (by positivity :
    (0 : ℝ) ≤ 2 * s))
  have h5 := mul_nonneg (sq_nonneg ‖prox g s x - prox g t x‖) (inv_nonneg.2 (by positivity :
    (0 : ℝ) ≤ 2 * t))
  dsimp only
  nlinarith

/-- **The proximal point is continuous in the step.** -/
theorem continuousOn_prox_step (hg : ClosedProperConvex g) (x : E) :
    ContinuousOn (fun τ => prox g τ x) (Ioi 0) := by
  intro t (ht : 0 < t)
  refine ContinuousAt.continuousWithinAt ?_
  set C := ‖prox g (2 * t) x - x‖ ^ 2
  have hbound : ∀ᶠ s in 𝓝 t,
      ‖prox g s x - prox g t x‖ ^ 2 ≤ 2 * t * (C * |(2 * t)⁻¹ - (2 * s)⁻¹|) := by
    filter_upwards [Ioo_mem_nhds (half_lt_self ht) (by linarith : t < 2 * t)] with s hs
    have hs0 : 0 < s := (half_pos ht).trans hs.1
    have h1 := toReal_add_le hg hs0 ht x x
    have h2 := toReal_add_le hg ht hs0 x x
    have hC (r : ℝ) (hr : 0 < r) (hr2 : r ≤ 2 * t) : ‖prox g r x - x‖ ^ 2 ≤ C :=
      monotoneOn_norm_prox_sub hg x hr (by positivity : (0 : ℝ) < 2 * t) hr2
    have hd : |‖prox g s x - x‖ ^ 2 - ‖prox g t x - x‖ ^ 2| ≤ C :=
      abs_sub_le_of_nonneg_of_le (sq_nonneg _) (hC s hs0 hs.2.le) (sq_nonneg _)
        (hC t ht (by linarith))
    have h3 := (le_abs_self _).trans_eq (abs_mul (‖prox g s x - x‖ ^ 2 - ‖prox g t x - x‖ ^ 2)
      ((2 * t)⁻¹ - (2 * s)⁻¹))
    have h4 := h3.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    have h5 := mul_nonneg (sq_nonneg ‖prox g t x - prox g s x‖) (inv_nonneg.2 (by positivity :
      (0 : ℝ) ≤ 2 * s))
    simp only [add_div, div_eq_mul_inv (‖_‖ ^ 2)] at h1 h2
    rw [← div_le_iff₀' (by positivity), div_eq_mul_inv]
    rw [norm_sub_rev (prox g s x) (prox g t x)] at h2 ⊢
    nlinarith
  have hlim : Tendsto (fun s => 2 * t * (C * |(2 * t)⁻¹ - (2 * s)⁻¹|)) (𝓝 t) (𝓝 0) := by
    have h : ContinuousAt (fun s => 2 * t * (C * |(2 * t)⁻¹ - (2 * s)⁻¹|)) t := by
      fun_prop (disch := positivity)
    simpa using h.tendsto
  have h := (squeeze_zero' (.of_forall fun _ => sq_nonneg _) hbound hlim).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
  exact tendsto_iff_norm_sub_tendsto_zero.2 h

/-- **The gradient of the Moreau envelope** is `(x - prox g τ x) / τ`. -/
theorem hasGradientAt_toReal_moreauYosida (hg : ClosedProperConvex g) (hτ : 0 < τ) (x : E) :
    HasGradientAt (fun y => (moreauYosida g τ.toNNReal y).toReal)
      (τ⁻¹ • (x - prox g τ x)) x := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun y => ‖y - x‖ ^ 2) ?_
    (Asymptotics.isLittleO_pow_sub_sub x one_lt_two)
  refine .of_bound (2 * τ)⁻¹ (.of_forall fun y => ?_)
  have h1 := toReal_add_le hg hτ hτ x y
  have h2 := toReal_add_le hg hτ hτ y x
  have hne := (lipschitzWith_prox hg hτ).norm_sub_le y x
  rw [NNReal.coe_one, one_mul] at hne
  have hmono : 0 ≤ ⟪y - x - (prox g τ y - prox g τ x), y - x⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_nonneg, sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hne (norm_nonneg _))
  have e1 : prox g τ x - y = (prox g τ x - x) - (y - x) := by abel
  have e2 : prox g τ y - x = (prox g τ y - y) + (y - x) := by abel
  have e3 : prox g τ y - y = (prox g τ x - x) - (y - x - (prox g τ y - prox g τ x)) := by abel
  have e4 : x - prox g τ x = -(prox g τ x - x) := by abel
  rw [e1, norm_sub_sq_real (prox g τ x - x) (y - x)] at h1
  rw [e2, norm_add_sq_real (prox g τ y - y) (y - x)] at h2
  have e5 : ⟪prox g τ y - y, y - x⟫ = ⟪prox g τ x - x, y - x⟫ -
      ⟪y - x - (prox g τ y - prox g τ x), y - x⟫ := by rw [e3, inner_sub_left]
  rw [moreauYosida_eq_prox hg hτ, moreauYosida_eq_prox hg hτ, EReal.toReal_coe,
    EReal.toReal_coe, real_inner_smul_left, e4, inner_neg_left, Real.norm_eq_abs,
    norm_pow, norm_norm, abs_le, inv_mul_eq_div τ]
  rw [e5] at h2
  have h6 := div_nonneg hmono hτ.le
  have h7 := div_nonneg (sq_nonneg ‖prox g τ y - prox g τ x‖) (by positivity : (0 : ℝ) ≤ 2 * τ)
  rw [norm_sub_rev (prox g τ x) (prox g τ y)] at h1
  ring_nf at h1 h2 h6 h7 ⊢
  constructor <;> linarith

/-- **The derivative of the Moreau envelope in the step** is `-‖x - prox g τ x‖² / (2τ²)`. -/
theorem hasDerivAt_toReal_moreauYosida_step (hg : ClosedProperConvex g) (hτ : 0 < τ) (x : E) :
    HasDerivAt (fun s => (moreauYosida g s.toNNReal x).toReal)
      (-‖x - prox g τ x‖ ^ 2 / (2 * τ ^ 2)) τ := by
  have hd (s : ℝ) : (edist x (prox g s x)).toReal = ‖x - prox g s x‖ := by
    rw [← dist_edist, dist_eq_norm]
  rw [← hd τ]
  refine TauCeti.hasDerivAt_toReal_moreauYosida (y := fun s => prox g s x) hτ ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds hτ] with s hs
    rw [moreauYosidaResolvent_eq_prox hg hs]
    exact mem_singleton _
  · rw [moreauYosida_eq_prox hg hτ]
    exact EReal.coe_ne_top _
  · rw [moreauYosida_eq_prox hg hτ]
    exact EReal.coe_ne_bot _
  · simp only [hd]
    exact (continuousAt_const.sub
      ((continuousOn_prox_step hg x).continuousAt (Ioi_mem_nhds hτ))).norm

end TauCeti.ClosedProperConvex
