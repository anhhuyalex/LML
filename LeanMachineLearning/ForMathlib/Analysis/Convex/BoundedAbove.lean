/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Convex functions that are bounded above

A convex function on a whole vector space is constant if it is bounded above. So a continuous convex
function with compact support on a noncompact space is zero.

## Main results

* `ConvexOn.apply_eq_of_forall_le`: a convex function that is bounded above is constant.
* `ConvexOn.eq_zero_of_hasCompactSupport`: a convex function with compact support is zero.
-/

public section

open Set

/-- **A convex function that is bounded above on the whole space is constant.** -/
theorem ConvexOn.apply_eq_of_forall_le {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {f : E → 𝕜} (hf : ConvexOn 𝕜 univ f)
    {B : 𝕜} (hB : ∀ x, f x ≤ B) (x y : E) : f x = f y := by
  suffices h : ∀ x y, f y ≤ f x from (h y x).antisymm (h x y)
  clear x y
  intro x y
  by_contra! h
  have hd : 0 < f y - f x := sub_pos.2 h
  set t := (B - f x) / (f y - f x) + 1 with ht
  have ht1 : 1 ≤ t := le_add_of_nonneg_left (div_nonneg (sub_nonneg.2 (hB x)) hd.le)
  have ht0 : 0 < t := one_pos.trans_le ht1
  -- `y` is between `x` and the point `x + t (y - x)`
  have h1 := hf.2 (mem_univ x) (mem_univ (x + t • (y - x)))
    (sub_nonneg.2 (inv_le_one_of_one_le₀ ht1)) (inv_nonneg.2 ht0.le) (sub_add_cancel 1 t⁻¹)
  have e : (1 - t⁻¹) • x + t⁻¹ • (x + t • (y - x)) = y := by
    rw [smul_add, inv_smul_smul₀ ht0.ne', sub_smul, one_smul]
    abel
  rw [e, smul_eq_mul, smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (hB (x + t • (y - x))) (inv_nonneg.2 ht0.le)
  have h3 : f y - f x ≤ t⁻¹ * (B - f x) := by linarith
  rw [le_inv_mul_iff₀ ht0, ht, add_mul, div_mul_cancel₀ _ hd.ne'] at h3
  linarith

/-- **A continuous convex function with compact support is zero,** on a noncompact space. -/
theorem ConvexOn.eq_zero_of_hasCompactSupport {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [NoncompactSpace E] {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    (hc : Continuous f) (hfc : HasCompactSupport f) : f = 0 := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hc
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hfc.isCompact.ne_univ
  exact funext fun x => (hf.apply_eq_of_forall_le (fun x => (le_abs_self _).trans (hB x)) x y).trans
    (image_eq_zero_of_notMem_tsupport hy)
