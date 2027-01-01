/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope

/-!
# Supporting slopes of a convex function with bounded increments

A convex function on an interval `[a, b]` has a supporting line at every interior point. If its
increments are between `0` and `K * (y - x)`, then there is one at the two end points as well, and
all slopes can be chosen in `[0, K]`. If a supporting line touches the graph at a second point, then
the slopes at the two points are equal.

## Main results

* `ConvexOn.exists_supporting_slope_mem_Icc`: supporting lines up to the end points.
* `monotoneOn_of_forall_add_mul_sub_le`: the slopes of supporting lines are nondecreasing.
* `monotoneOn_mul_sub_of_forall_add_mul_sub_le`: their intercepts are nonincreasing on a set of
  nonnegative numbers.
* `eq_of_add_mul_sub_eq_of_forall_add_mul_sub_le`: equality in a supporting line.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- **Supporting lines with bounded slopes, up to the end points.** If `f` is convex on `[a, b]` and
`0 ≤ f y - f x ≤ K * (y - x)` for `x ≤ y`, then `f` has a supporting line with a slope in `[0, K]`
at every point of `[a, b]`. -/
theorem ConvexOn.exists_supporting_slope_mem_Icc {f : ℝ → ℝ} {a b K : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hK : 0 ≤ K) (hmono : MonotoneOn f (Icc a b))
    (hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f y - f x ≤ K * (y - x)) {x : ℝ}
    (hx : x ∈ Icc a b) : ∃ s ∈ Icc 0 K, ∀ y ∈ Icc a b, f x + s * (y - x) ≤ f y := by
  set S := insert 0 ((fun z => (f x - f z) / (x - z)) '' Ico a x) with hS
  have hmem {z : ℝ} (hz : z ∈ Ico a x) : z ∈ Icc a b := ⟨hz.1, hz.2.le.trans hx.2⟩
  have hub : ∀ s ∈ S, s ≤ K := by
    refine forall_mem_insert.2 ⟨hK, forall_mem_image.2 fun z hz => ?_⟩
    exact (div_le_iff₀ (sub_pos.2 hz.2)).2 (hle z (hmem hz) x hx hz.2.le)
  have hbdd : BddAbove S := ⟨K, hub⟩
  refine ⟨sSup S, ⟨le_csSup hbdd (mem_insert _ _), csSup_le (insert_nonempty _ _) hub⟩,
    fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | rfl | h
  · have h1 := le_csSup hbdd (mem_insert_of_mem 0 (mem_image_of_mem _ (⟨hy.1, h⟩ : y ∈ Ico a x)))
    rw [div_le_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 : sSup S ≤ (f y - f x) / (y - x) := by
      refine csSup_le (insert_nonempty _ _) (forall_mem_insert.2 ⟨div_nonneg
        (sub_nonneg.2 (hmono hx hy h.le)) (sub_nonneg.2 h.le), forall_mem_image.2 fun z hz => ?_⟩)
      exact hf.slope_mono_adjacent (hmem hz) hy hz.2 h
    rw [le_div_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- **Slopes of supporting lines are nondecreasing.** If for every point `x` of `S` the line through
the graph of `F` at `x` with slope `d x` lies below `F` on `S`, then `d` is monotone on `S`. -/
theorem monotoneOn_of_forall_add_mul_sub_le {F d : ℝ → ℝ} {S : Set ℝ}
    (hF : ∀ x ∈ S, ∀ y ∈ S, F x + d x * (y - x) ≤ F y) : MonotoneOn d S := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | h
  · rfl
  · refine le_of_mul_le_mul_right ?_ (sub_pos.2 h)
    linarith [hF x hx y hy, hF y hy x hx]

/-- **The intercepts of supporting lines are nonincreasing** on a set `S` of nonnegative numbers: if
the line through the graph of `F` at `x` with slope `d x` lies below `F` on `S`, for every `x ∈ S`,
then `x ↦ x * d x - F x` is nondecreasing on `S`. -/
theorem monotoneOn_mul_sub_of_forall_add_mul_sub_le {F d : ℝ → ℝ} {S : Set ℝ}
    (hF : ∀ x ∈ S, ∀ y ∈ S, F x + d x * (y - x) ≤ F y) (hS : ∀ x ∈ S, 0 ≤ x) :
    MonotoneOn (fun x => x * d x - F x) S := fun x hx y hy hxy => by
  dsimp only
  linarith only [hF y hy x hx, mul_le_mul_of_nonneg_left
    (monotoneOn_of_forall_add_mul_sub_le hF hx hy hxy) (hS x hx)]

/-- **Equality in a supporting line forces equal slopes.** Let `F y ≥ F x + d x * (y - x)` for all
points `x, y` of a convex set `S`, and let the slope `d` be continuous on `S`. If equality holds for
two points `x = t` and `y = s`, then `d s = d t`. The function `F` is affine between them. -/
theorem eq_of_add_mul_sub_eq_of_forall_add_mul_sub_le {F d : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hF : ∀ x ∈ S, ∀ y ∈ S, F x + d x * (y - x) ≤ F y) (hd : ContinuousOn d S) {s t : ℝ}
    (hs : s ∈ S) (ht : t ∈ S) (h : F t + d t * (s - t) = F s) : d s = d t := by
  rcases eq_or_ne s t with rfl | hst
  · rfl
  have hu {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : s + x * (t - s) ∈ S := by
    simpa using hS.add_smul_sub_mem hs ht (Ioo_subset_Icc_self hx)
  have hlim : Tendsto (fun x : ℝ => s + x * (t - s)) (𝓝[>] 0) (𝓝[S] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun x : ℝ => s + x * (t - s) := by fun_prop
      exact (hc.tendsto' 0 s (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx using hu hx
  refine tendsto_nhds_unique ((hd s hs).tendsto.comp hlim) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have h1 := hF _ (hu hx) s hs
  have h2 := hF _ (hu hx) t ht
  have h3 := hF t ht _ (hu hx)
  rw [Function.comp_apply]
  generalize d (s + x * (t - s)) = e at h1 h2
  have h4 : x * ((e - d t) * (t - s)) ≥ 0 := by linarith
  have h5 : (1 - x) * ((e - d t) * (t - s)) ≤ 0 := by linarith
  have h6 : (e - d t) * (t - s) = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right h5 (sub_pos.2 hx.2)) (nonneg_of_mul_nonneg_right h4 hx.1)
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right (sub_ne_zero.2 hst.symm))).symm
