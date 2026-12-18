/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Primitives of monotone functions

The primitive of a function that is monotone on an interval is convex there, and a function that
is concave on every block of a partition and nonnegative at its nodes is nonnegative everywhere.

## Main results

* `MonotoneOn.convexOn_intervalIntegral_right`: `x ↦ ∫ u in a..x, p u` is convex on `[a, b]` if `p`
  is monotone on `(a, b)` and integrable on `[a, b]`.
* `MonotoneOn.concaveOn_intervalIntegral_left`: then `x ↦ ∫ u in x..b, p u` is concave on `[a, b]`.
* `nonneg_of_forall_concaveOn_Icc_succ`: a function concave on each `[ζ i, ζ (i + 1)]` and
  nonnegative at the nodes `ζ j` is nonnegative on `[ζ 0, ζ k]`.
-/

@[expose] public section

open MeasureTheory Set

variable {p : ℝ → ℝ} {a b : ℝ}

/-- **The primitive of a monotone function is convex.** If `p` is monotone on `(a, b)` and
integrable on `[a, b]`, then `x ↦ ∫ u in a..x, p u` is convex on `[a, b]`: its slope over `[x, y]`
is at most `p y`, which is at most its slope over `[y, z]`. -/
theorem MonotoneOn.convexOn_intervalIntegral_right (hp : MonotoneOn p (Ioo a b))
    (hi : IntervalIntegrable p volume a b) :
    ConvexOn ℝ (Icc a b) fun x => ∫ u in a..x, p u := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc a b) fun {x y z} hx hz hxy hyz => ?_
  have hy : y ∈ Ioo a b := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
  have hsub : ∀ {c d}, c ∈ Icc a b → d ∈ Icc a b → IntervalIntegrable p volume c d :=
    fun hc hd => hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hd))
  have hyI : y ∈ Icc a b := Ioo_subset_Icc_self hy
  rw [intervalIntegral.integral_interval_sub_left (hsub (left_mem_Icc.2 (hx.1.trans hx.2)) hyI)
      (hsub (left_mem_Icc.2 (hx.1.trans hx.2)) hx),
    intervalIntegral.integral_interval_sub_left (hsub (left_mem_Icc.2 (hx.1.trans hx.2)) hz)
      (hsub (left_mem_Icc.2 (hx.1.trans hx.2)) hyI),
    div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)]
  have h1 : ∫ u in x..y, p u ≤ ∫ _ in x..y, p y :=
    intervalIntegral.integral_mono_on_of_le_Ioo hxy.le (hsub hx hyI) intervalIntegrable_const
      fun u hu => hp ⟨hx.1.trans_lt hu.1, hu.2.trans hy.2⟩ hy hu.2.le
  have h2 : ∫ _ in y..z, p y ≤ ∫ u in y..z, p u :=
    intervalIntegral.integral_mono_on_of_le_Ioo hyz.le intervalIntegrable_const (hsub hyI hz)
      fun u hu => hp hy ⟨hy.1.trans hu.1, hu.2.trans_le hz.2⟩ hu.1.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  calc (∫ u in x..y, p u) * (z - y) ≤ (y - x) * p y * (z - y) :=
        mul_le_mul_of_nonneg_right h1 (sub_pos.2 hyz).le
    _ = (y - x) * ((z - y) * p y) := by ring
    _ ≤ (y - x) * ∫ u in y..z, p u := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hxy).le
    _ = (∫ u in y..z, p u) * (y - x) := mul_comm _ _

/-- **The tail integral of a monotone function is concave.** If `p` is monotone on `(a, b)` and
integrable on `[a, b]`, then `x ↦ ∫ u in x..b, p u` is concave on `[a, b]`. -/
theorem MonotoneOn.concaveOn_intervalIntegral_left (hp : MonotoneOn p (Ioo a b))
    (hi : IntervalIntegrable p volume a b) :
    ConcaveOn ℝ (Icc a b) fun x => ∫ u in x..b, p u := by
  refine ((hp.convexOn_intervalIntegral_right hi).neg.add_const (∫ u in a..b, p u)).congr
    fun x hx => ?_
  have hsub : ∀ {c d}, c ∈ Icc a b → d ∈ Icc a b → IntervalIntegrable p volume c d :=
    fun hc hd => hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hd))
  have ha : a ∈ Icc a b := left_mem_Icc.2 (hx.1.trans hx.2)
  have hb : b ∈ Icc a b := right_mem_Icc.2 (hx.1.trans hx.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub ha hx) (hsub hx hb), Pi.add_apply,
    Pi.neg_apply]
  ring

/-- **Concave on every block and nonnegative at the nodes.** If `ζ` is monotone on `{0, …, k}`,
`D` is concave on each `[ζ i, ζ (i + 1)]` and `0 ≤ D (ζ j)` for `j ≤ k`, then `0 ≤ D` on
`[ζ 0, ζ k]`. -/
theorem nonneg_of_forall_concaveOn_Icc_succ {ζ : ℕ → ℝ} {D : ℝ → ℝ} {k : ℕ}
    (hζ : MonotoneOn ζ (Iic k)) (hD : ∀ i < k, ConcaveOn ℝ (Icc (ζ i) (ζ (i + 1))) D)
    (h0 : ∀ j ≤ k, 0 ≤ D (ζ j)) : ∀ s ∈ Icc (ζ 0) (ζ k), 0 ≤ D s := by
  induction k with
  | zero =>
    intro s hs
    rw [le_antisymm hs.2 hs.1]
    exact h0 0 le_rfl
  | succ k ih =>
    intro s hs
    rcases le_total s (ζ k) with hsk | hsk
    · exact ih (hζ.mono (Iic_subset_Iic.2 k.le_succ)) (fun i hi => hD i (hi.trans k.lt_succ_self))
        (fun j hj => h0 j (hj.trans k.le_succ)) s ⟨hs.1, hsk⟩
    · have hk : ζ k ≤ ζ (k + 1) := hζ (mem_Iic.2 k.le_succ) self_mem_Iic k.le_succ
      exact (le_min (h0 k k.le_succ) (h0 (k + 1) le_rfl)).trans
        ((hD k k.lt_succ_self).min_le_of_mem_Icc (left_mem_Icc.2 hk) (right_mem_Icc.2 hk)
          ⟨hsk, hs.2⟩)
