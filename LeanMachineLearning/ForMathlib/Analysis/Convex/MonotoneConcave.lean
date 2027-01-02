/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Module.Defs

/-!
# Iterating monotone concave maps on an order interval

Let `F` be monotone and concave on the order interval `[0, e]` of an ordered module, with
`r • e ≤ F 0` and `F e ≤ e`. The iterates from `0` increase, the iterates from `e` decrease, and
the two sequences close up geometrically: `(1 - (1 - r) ^ n) • F^[n] e ≤ F^[n] 0`. In particular
`F` has at most one fixed point in `[0, e]`, and no contraction property in any norm is assumed.

## Main results

* `ConcaveOn.smul_le_map_of_smul_le`: one step, for two points `t • y ≤ x`; it also allows
  comparing two different maps.
* `ConcaveOn.smul_iterate_le_iterate`: the iterates from the two ends.
* `ConcaveOn.strictMonoOn_of_forall_exists_lt`: a monotone concave function of one variable without
  a largest value is strictly increasing.
-/

@[expose] public section

open Set Function

variable {𝕜 E H : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module 𝕜 E] [PosSMulMono 𝕜 E]
  [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H] [Module 𝕜 H] [PosSMulMono 𝕜 H]

omit [IsOrderedAddMonoid E] in
/-- **A monotone concave map improves the ratio between two ordered points.** Let `G` be monotone
and concave on `[0, e]` with `r • b ≤ G 0`. If `t • y ≤ x`, and `z ≤ b` satisfies `s • z ≤ G y`,
then `(t * s + (1 - t) * r) • z ≤ G x`. -/
theorem ConcaveOn.smul_le_map_of_smul_le {G : E → H} {e x y : E} {b z : H} {r s t : 𝕜}
    (hc : ConcaveOn 𝕜 (Icc 0 e) G) (hm : MonotoneOn G (Icc 0 e)) (h0 : r • b ≤ G 0)
    (hr : 0 ≤ r) (hz : z ≤ b) (hzy : s • z ≤ G y) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x ∈ Icc 0 e) (hy : y ∈ Icc 0 e) (hyx : t • y ≤ x) :
    (t * s + (1 - t) * r) • z ≤ G x := by
  have h00 : (0 : E) ∈ Icc (0 : E) e := ⟨le_rfl, hy.1.trans hy.2⟩
  have hty : t • y ∈ Icc (0 : E) e := ⟨smul_nonneg ht hy.1, hyx.trans hx.2⟩
  refine le_trans ?_ (hm hty hx hyx)
  have h := hc.2 hy h00 ht (sub_nonneg.2 ht1) (add_sub_cancel _ _)
  rw [smul_zero, add_zero] at h
  refine le_trans ?_ h
  rw [add_smul, mul_smul, mul_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left hzy ht) (smul_le_smul_of_nonneg_left
    ((smul_le_smul_of_nonneg_left hz hr).trans h0) (sub_nonneg.2 ht1))

/-- **The iterates of a monotone concave map from the two ends of `[0, e]` close up
geometrically**: if `r • e ≤ F 0` and `F e ≤ e`, then both iterates stay in `[0, e]`, in order, and
`(1 - (1 - r) ^ n) • F^[n] e ≤ F^[n] 0`. -/
theorem ConcaveOn.smul_iterate_le_iterate {F : E → E} {e : E} {r : 𝕜}
    (hc : ConcaveOn 𝕜 (Icc 0 e) F) (hm : MonotoneOn F (Icc 0 e)) (h0 : r • e ≤ F 0)
    (he : F e ≤ e) (hr : 0 ≤ r) (hr1 : r ≤ 1) (he0 : 0 ≤ e) (n : ℕ) :
    F^[n] 0 ∈ Icc 0 e ∧ F^[n] e ∈ Icc 0 e ∧ F^[n] 0 ≤ F^[n] e ∧
      (1 - (1 - r) ^ n) • F^[n] e ≤ F^[n] 0 := by
  have h00 : (0 : E) ∈ Icc (0 : E) e := ⟨le_rfl, he0⟩
  have hee : e ∈ Icc (0 : E) e := ⟨he0, le_rfl⟩
  have hF0 : 0 ≤ F 0 := (smul_nonneg hr he0).trans h0
  have hmaps : MapsTo F (Icc 0 e) (Icc 0 e) := fun x hx =>
    ⟨hF0.trans (hm h00 hx hx.1), (hm hx hee hx.2).trans he⟩
  induction n with
  | zero => exact ⟨h00, hee, he0, by simp⟩
  | succ n ih =>
    obtain ⟨hx, hy, hxy, hrat⟩ := ih
    simp only [iterate_succ_apply']
    refine ⟨hmaps hx, hmaps hy, hm hx hy hxy, ?_⟩
    have hq : 0 ≤ (1 - r) ^ n := pow_nonneg (sub_nonneg.2 hr1) n
    have hq1 : (1 - r) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.2 hr1) (sub_le_self _ hr)
    have h := hc.smul_le_map_of_smul_le hm h0 hr (hmaps hy).2 (s := 1) (by rw [one_smul])
      (sub_nonneg.2 hq1) (sub_le_self _ hq) hx hy hrat
    rwa [show (1 - (1 - r) ^ n) * 1 + (1 - (1 - (1 - r) ^ n)) * r = 1 - (1 - r) ^ (n + 1) by
      ring] at h

/-- A monotone concave function of one variable without a largest value is strictly increasing. -/
theorem ConcaveOn.strictMonoOn_of_forall_exists_lt {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] [Module 𝕜 β] [PosSMulStrictMono 𝕜 β] {s : Set 𝕜} {f : 𝕜 → β}
    (hc : ConcaveOn 𝕜 s f) (hm : MonotoneOn f s) (h : ∀ x ∈ s, ∃ z ∈ s, f x < f z) :
    StrictMonoOn f s := by
  refine fun x hx y hy hxy => lt_of_not_ge fun hyx => ?_
  obtain ⟨z, hz, hyz⟩ := h y hy
  exact hyz.not_ge (hc.right_le_of_le_left'' hx hz hxy
    (le_of_not_ge fun hzy => hyz.not_ge (hm hz hy hzy)) hyx)
