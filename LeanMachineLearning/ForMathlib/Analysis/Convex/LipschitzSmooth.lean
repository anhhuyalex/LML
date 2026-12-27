/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.SecondDifference
public import TauCeti.Analysis.Optimization.LipschitzSmooth
import TauCeti.Analysis.Convex.Strong

/-!
# Convex functions with small second differences have a Lipschitz derivative

Let `f` be a continuous convex function on a real normed space, and suppose that
`f (x + v) + f (x - v) - 2 f x ≤ K ‖v‖ ^ 2` for all `x` and `v`. Then `f` is differentiable, the
error of its first Taylor polynomial is at most `K / 2 ‖v‖ ^ 2`, and the derivative is
`K`-Lipschitz. For convex functions the three properties are equivalent. The norm need not come from
an inner product, and the space need not be complete.

The bound for the second differences is stable under infima and pointwise limits. So these theorems
give the regularity of a function that is defined by a variational formula, if it is also convex.

## Main results

* `ConvexOn.lipschitzSmoothWith_of_add_sub_two_mul_le`: the bound for the Taylor polynomial.
* `ConvexOn.lipschitzWith_fderiv`: the derivative of a convex `K`-smooth function is `K`-Lipschitz.
* `ConvexOn.lipschitzSmoothWith_iff_add_sub_two_mul_le`: the characterization by second differences.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.5, for
  the Euclidean space.
-/

public section

open Asymptotics Filter Set Topology TauCeti
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0} {f : E → ℝ}

/-- **The quadratic upper bound from the second differences.** If `f` is differentiable at `x` and
all second differences of `f` satisfy `f (y + v) + f (y - v) - 2 f y ≤ K ‖v‖ ^ 2`, then
`f (x + v) - f x - f' x v ≤ K / 2 ‖v‖ ^ 2`. The function need not be convex. -/
theorem sub_sub_fderiv_le_of_add_sub_two_mul_le {K : ℝ} {x : E} (hd : DifferentiableAt ℝ f x)
    (h : ∀ y v, f (y + v) + f (y - v) - 2 * f y ≤ K * ‖v‖ ^ 2) (v : E) :
    f (x + v) - f x - fderiv ℝ f x v ≤ K / 2 * ‖v‖ ^ 2 := by
  -- the difference `g` of the two sides satisfies `g v ≤ 2 g (v / 2)`
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, ∀ v, g v = f (x + v) - f x - fderiv ℝ f x v - K / 2 * ‖v‖ ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hhalf (w : E) : g w ≤ 2 * g ((2⁻¹ : ℝ) • w) := by
    have h1 := h (x + (2⁻¹ : ℝ) • w) ((2⁻¹ : ℝ) • w)
    rw [add_sub_cancel_right, add_assoc, ← add_smul] at h1
    norm_num [norm_smul, mul_pow] at h1
    simp only [hg, map_smul, smul_eq_mul, norm_smul, mul_pow]
    norm_num
    linarith
  have hiter (n : ℕ) : g v ≤ 2 ^ n * g (((2 : ℝ) ^ n)⁻¹ • v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((mul_le_mul_of_nonneg_left (hhalf _) (by positivity)).trans_eq ?_)
      rw [smul_smul, ← mul_inv, ← pow_succ']
      ring
  -- the difference is `o(t)` along the line in the direction `v`
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * g (t • v)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd.hasFDerivAt) h2
    have h3 := (h1.tendsto_slope_zero.sub_const (fderiv ℝ f x v)).sub
      (((continuous_id.mul_const (K / 2 * ‖v‖ ^ 2)).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds)
    rw [sub_self, sub_zero] at h3
    refine h3.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    have ht : t ≠ 0 := ht
    simp only [hg, zero_add, zero_smul, add_zero, smul_eq_mul, map_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, id]
    field_simp
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two), .of_forall fun n => by simp⟩
  have h0 := ge_of_tendsto' (hslope.comp hpow) fun n => by
    simpa only [Function.comp_apply, inv_inv] using hiter n
  rw [hg] at h0
  linarith

/-- **A convex function with small second differences is `K`-smooth.** Let `f` be convex and
continuous, with `f (x + v) + f (x - v) - 2 f x ≤ K ‖v‖ ^ 2`. Then `f` is differentiable, and the
error of the first Taylor polynomial is at most `K / 2 ‖v‖ ^ 2`. -/
theorem ConvexOn.lipschitzSmoothWith_of_add_sub_two_mul_le (hf : ConvexOn ℝ univ f)
    (hc : Continuous f) (h : ∀ x v, f (x + v) + f (x - v) - 2 * f x ≤ K * ‖v‖ ^ 2) :
    LipschitzSmoothWith ℝ K f := by
  have hd : Differentiable ℝ f := fun x => by
    refine hf.differentiableAt_of_isLittleO univ_mem hc.continuousAt
      (IsBigO.trans_isLittleO (g := fun v : E => ‖v‖ ^ 2) (.of_bound K (.of_forall fun v => ?_))
        (isLittleO_norm_pow_id one_lt_two))
    have h1 := hf.two_mul_le_add_sub (mem_univ (x + v)) (mem_univ (x - v))
    rw [Real.norm_of_nonneg (by linarith), norm_pow, norm_norm]
    exact h x v
  refine ⟨hd, fun x y => ?_⟩
  have h1 := sub_sub_fderiv_le_of_add_sub_two_mul_le (hd x) h (y - x)
  have h2 := hf.add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    (hd x).hasFDerivAt.hasFDerivWithinAt
  rw [add_sub_cancel] at h1
  rwa [Real.norm_of_nonneg (by linarith), dist_eq_norm_sub']

/-- **The derivative of a convex `K`-smooth function is `K`-Lipschitz,** on every real normed space.
On an inner product space convexity is not needed, see
`TauCeti.LipschitzSmoothWith.lipschitzWith_fderiv`. -/
theorem ConvexOn.lipschitzWith_fderiv (hf : ConvexOn ℝ univ f) (hK : LipschitzSmoothWith ℝ K f) :
    LipschitzWith K (fderiv ℝ f) := by
  have hlow (x y : E) := hf.add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    (hK.differentiable x).hasFDerivAt.hasFDerivWithinAt
  have hup (x v : E) : f (x + v) ≤ f x + fderiv ℝ f x v + K / 2 * ‖v‖ ^ 2 := by
    have h := (Real.le_norm_self _).trans (hK.fderiv_norm_le x (x + v))
    rw [dist_eq_norm_sub', add_sub_cancel_left] at h
    linarith
  -- compare the tangent at one point with the quadratic upper bound at the other point
  have key (x y v : E) : 2 * (fderiv ℝ f x - fderiv ℝ f y) v ≤
      (fderiv ℝ f x - fderiv ℝ f y) (x - y) + K * ‖v‖ ^ 2 := by
    have h1 := (hlow y (x + -v)).trans (hup x (-v))
    have h2 := (hlow x (y + v)).trans (hup y v)
    simp only [map_sub, map_add, map_neg, norm_neg, sub_apply] at h1 h2 ⊢
    linarith
  refine lipschitzWith_iff_norm_sub_le.2 fun x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hle (w : E) (hw : ‖w‖ = 1) : (fderiv ℝ f x - fderiv ℝ f y) w ≤ K * ‖x - y‖ := by
    have h1 := key x y (x - y)
    have h2 := key x y (‖x - y‖ • w)
    simp only [map_smul, smul_eq_mul, norm_smul, norm_norm, hw, mul_one] at h2
    exact le_of_mul_le_mul_left (by linarith) hr
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw =>
    abs_le.2 ⟨?_, hle w hw⟩
  have := hle (-w) (by rwa [norm_neg])
  rw [map_neg] at this
  linarith

/-- **For a continuous convex function, `K`-smoothness is a bound for the second differences.** -/
theorem ConvexOn.lipschitzSmoothWith_iff_add_sub_two_mul_le (hf : ConvexOn ℝ univ f)
    (hc : Continuous f) : LipschitzSmoothWith ℝ K f ↔
      ∀ x v, f (x + v) + f (x - v) - 2 * f x ≤ K * ‖v‖ ^ 2 := by
  refine ⟨fun h x v => ?_, hf.lipschitzSmoothWith_of_add_sub_two_mul_le hc⟩
  have h1 := (Real.le_norm_self _).trans (h.fderiv_norm_le x (x + v))
  have h2 := (Real.le_norm_self _).trans (h.fderiv_norm_le x (x - v))
  rw [dist_eq_norm_sub', add_sub_cancel_left] at h1
  rw [dist_eq_norm_sub', sub_sub_cancel_left, map_neg, norm_neg] at h2
  linarith
