/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The maximum of a concave function from three values

Let `f` be concave and let `x < y < z` with `f x < f y` and `f z < f y`. Then `f` has a maximum
point strictly between `x` and `z`, and the extrapolated secant lines bound the maximum in terms of
the three values.

## Main results

* `ConcaveOn.le_add_div_mul_sub_of_lt`, `ConcaveOn.le_add_div_mul_sub_of_gt`: the extrapolation of
  a secant line lies above a concave function.
* `ConcaveOn.exists_isMaxOn_Ioo_le_add_max`: the maximum point and the bound of the maximum.
-/

public section

open Set

section Field

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {s : Set 𝕜} {f : 𝕜 → 𝕜}
  {x y z : 𝕜}

/-- On the right of `y`, a concave function lies below the secant line through `x < y`. -/
theorem ConcaveOn.le_add_div_mul_sub_of_lt (hf : ConcaveOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s)
    (hxy : x < y) (hyz : y < z) : f z ≤ f y + (f y - f x) / (y - x) * (z - y) := by
  have h := hf.slope_anti_adjacent hx hz hxy hyz
  rw [div_le_iff₀ (sub_pos.2 hyz)] at h
  linarith

/-- On the left of `y`, a concave function lies below the secant line through `y < z`. -/
theorem ConcaveOn.le_add_div_mul_sub_of_gt (hf : ConcaveOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s)
    (hxy : x < y) (hyz : y < z) : f x ≤ f y + (f y - f z) / (z - y) * (y - x) := by
  have h := hf.slope_anti_adjacent hx hz hxy hyz
  rw [le_div_iff₀ (sub_pos.2 hxy)] at h
  have e : (f y - f z) / (z - y) = -((f z - f y) / (z - y)) := by rw [← neg_div, neg_sub]
  rw [e]
  linarith

end Field

/-- **The maximum of a concave function from three values.** If `f` is concave and continuous on
`[x, z]`, and its value at `y ∈ (x, z)` is larger than both `f x` and `f z`, then `f` has a maximum
point in `(x, z)`, and the maximum exceeds `f y` at most by the extrapolation of the two secant
lines. -/
theorem ConcaveOn.exists_isMaxOn_Ioo_le_add_max {f : ℝ → ℝ} {x y z : ℝ}
    (hf : ConcaveOn ℝ (Icc x z) f) (hc : ContinuousOn f (Icc x z)) (hxy : x < y) (hyz : y < z)
    (h1 : f x < f y) (h2 : f z < f y) :
    ∃ w ∈ Ioo x z, IsMaxOn f (Icc x z) w ∧
      f w ≤ f y + max ((f y - f x) / (y - x) * (z - y)) ((f y - f z) / (z - y) * (y - x)) := by
  have hxz := hxy.trans hyz
  obtain ⟨w, hw, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxz.le) hc
  have hyw : f y ≤ f w := hm ⟨hxy.le, hyz.le⟩
  have hw' : w ∈ Ioo x z := ⟨hw.1.lt_of_ne fun h => by subst h; linarith,
    hw.2.lt_of_ne fun h => by subst h; linarith⟩
  refine ⟨w, hw', hm, ?_⟩
  have p1 : 0 ≤ (f y - f x) / (y - x) := div_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (f y - f z) / (z - y) := div_nonneg (by linarith) (by linarith)
  rcases lt_trichotomy w y with h | h | h
  · refine (hf.le_add_div_mul_sub_of_gt hw (right_mem_Icc.2 hxz.le) h hyz).trans
      (add_le_add le_rfl (le_trans ?_ (le_max_right _ _)))
    exact mul_le_mul_of_nonneg_left (by linarith [hw.1]) p2
  · rw [h]
    exact le_add_of_nonneg_right (le_max_of_le_left (mul_nonneg p1 (by linarith)))
  · refine (hf.le_add_div_mul_sub_of_lt (left_mem_Icc.2 hxz.le) hw hxy h).trans
      (add_le_add le_rfl (le_trans ?_ (le_max_left _ _)))
    exact mul_le_mul_of_nonneg_left (by linarith [hw.2]) p1
