/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Scaling the orthogonal complement of an axis

For a unit vector `e` of a real inner product space, `axisScaling e s` is the linear map that fixes
`e` and multiplies the orthogonal complement of `e` by `s`:
`axisScaling e s z = s • z + (1 - s) • ⟪e, z⟫ • e`.

## Main results

* `axisScaling_one`, `axisScaling_self`: it is the identity for `s = 1`, and it fixes `e`;
* `inner_axisScaling_left`: it is symmetric;
* `norm_sq_axisScaling`: `‖axisScaling e s z‖² = s² ‖z‖² + (1 - s²) ⟪e, z⟫²`;
* `norm_axisScaling_le`: it is a contraction for `|s| ≤ 1`;
* `axisScaling_axisScaling`: the maps with the same axis compose by multiplying the factors;
* `axisScaling_single_apply`, `norm_sq_axisScaling_single`: the coordinates and the norm for a
  coordinate axis of `ℝ^κ`.
-/

@[expose] public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear map `z ↦ s • z + (1 - s) • ⟪e, z⟫ • e`. For a unit vector `e` it fixes `e` and
multiplies the orthogonal complement of `e` by `s`. -/
noncomputable def axisScaling (e : E) (s : ℝ) : E →L[ℝ] E :=
  s • ContinuousLinearMap.id ℝ E + (1 - s) • (innerSL ℝ e).smulRight e

theorem axisScaling_apply (e : E) (s : ℝ) (z : E) :
    axisScaling e s z = s • z + ((1 - s) * ⟪e, z⟫) • e := by
  simp [axisScaling, smul_smul]

@[simp]
theorem axisScaling_one (e : E) : axisScaling e 1 = ContinuousLinearMap.id ℝ E := by
  simp [axisScaling]

/-- The map is symmetric. -/
theorem inner_axisScaling_left (e : E) (s : ℝ) (x z : E) :
    ⟪axisScaling e s x, z⟫ = ⟪x, axisScaling e s z⟫ := by
  simp only [axisScaling_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_comm x e]
  ring

variable {e : E}

/-- The axis is fixed. -/
theorem axisScaling_self (he : ‖e‖ = 1) (s : ℝ) : axisScaling e s e = e := by
  rw [axisScaling_apply, real_inner_self_eq_norm_sq, he, ← add_smul]
  simp

/-- The component along the axis does not change. -/
theorem inner_axisScaling (he : ‖e‖ = 1) (s : ℝ) (z : E) : ⟪e, axisScaling e s z⟫ = ⟪e, z⟫ := by
  rw [← inner_axisScaling_left, axisScaling_self he]

/-- The squared norm of the image. -/
theorem norm_sq_axisScaling (he : ‖e‖ = 1) (s : ℝ) (z : E) :
    ‖axisScaling e s z‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 + (1 - s ^ 2) * ⟪e, z⟫ ^ 2 := by
  rw [axisScaling_apply, norm_add_sq_real, norm_smul, norm_smul, he, inner_smul_left,
    inner_smul_right, real_inner_comm e z, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, conj_trivial]
  ring

/-- The square of the component along a unit vector is at most the square of the norm. -/
theorem sq_inner_le_norm_sq_of_norm_eq_one (he : ‖e‖ = 1) (z : E) : ⟪e, z⟫ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h := abs_real_inner_le_norm e z
  rw [he, one_mul] at h
  exact sq_le_sq.2 (h.trans (le_abs_self _))

/-- The map is a contraction for `|s| ≤ 1`. -/
theorem norm_axisScaling_le (he : ‖e‖ = 1) {s : ℝ} (hs : |s| ≤ 1) (z : E) :
    ‖axisScaling e s z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  rw [norm_sq_axisScaling he]
  linarith [mul_le_mul_of_nonneg_left (sq_inner_le_norm_sq_of_norm_eq_one he z) h1]

/-- Two scalings with the same axis compose to the scaling with the product of the factors. -/
theorem axisScaling_axisScaling (he : ‖e‖ = 1) (s t : ℝ) (z : E) :
    axisScaling e s (axisScaling e t z) = axisScaling e (s * t) z := by
  rw [axisScaling_apply e s, inner_axisScaling he, axisScaling_apply, axisScaling_apply, smul_add,
    smul_smul, smul_smul, add_assoc, ← add_smul]
  ring_nf

/-- The operator norm is at most one for `|s| ≤ 1`. -/
theorem opNorm_axisScaling_le_one (he : ‖e‖ = 1) {s : ℝ} (hs : |s| ≤ 1) : ‖axisScaling e s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
    (norm_axisScaling_le he hs z).trans_eq (one_mul _).symm

/-- Subtracting a multiple of the axis does not change the squared distance to the axis. -/
theorem norm_sq_sub_smul_sub_sq_inner (he : ‖e‖ = 1) (t : ℝ) (z : E) :
    ‖z - t • e‖ ^ 2 - ⟪e, z - t • e⟫ ^ 2 = ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, he, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he, real_inner_comm e z, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Points near `t e` after the scaling.** If `z` is at distance at least `2 r` from the point
`t e` of the axis, then `S z` is at distance at least `r` from it, or `s² ≤ 1 / 2`, `S z` is at
distance at most `r` from it and `z` is at distance at least `r` from the axis. -/
theorem le_dist_axisScaling_or (he : ‖e‖ = 1) {s r t : ℝ} (hr : 0 ≤ r) {z : E}
    (hz : 2 * r ≤ dist z (t • e)) :
    r ≤ dist (axisScaling e s z) (t • e) ∨
      s ^ 2 ≤ 1 / 2 ∧ dist (axisScaling e s z) (t • e) ≤ r ∧ r ^ 2 ≤ ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [not_le] at h
  have hS : axisScaling e s z - t • e = axisScaling e s (z - t • e) := by
    rw [map_sub, map_smul, axisScaling_self he]
  have h1 := norm_sq_axisScaling he s (z - t • e)
  have h2 := norm_sq_sub_smul_sub_sq_inner he t z
  have h3 := sq_inner_le_norm_sq_of_norm_eq_one he (z - t • e)
  rw [← hS, ← dist_eq_norm, ← dist_eq_norm] at h1
  rw [← dist_eq_norm] at h2 h3
  have h4 : (2 * r) ^ 2 ≤ dist z (t • e) ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
  have h5 : dist (axisScaling e s z) (t • e) ^ 2 < r ^ 2 := pow_lt_pow_left₀ h dist_nonneg
      two_ne_zero
  refine ⟨?_, h.le, ?_⟩
  · by_contra hs2
    nlinarith [mul_nonneg (sub_nonneg.2 (not_le.1 hs2).le) (sub_nonneg.2 h3)]
  · nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 h3)]

section Coordinates

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For a coordinate axis, all the other coordinates are multiplied by `s`. -/
theorem axisScaling_single_apply (k₀ : κ) (s : ℝ) (v : EuclideanSpace ℝ κ) (k : κ) :
    axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s v k = if k = k₀ then v k else s * v k := by
  rw [axisScaling_apply, EuclideanSpace.inner_single_left]
  by_cases hk : k = k₀
  · subst hk
    simp
    ring
  · simp [hk]

/-- The squared norm for a coordinate axis. -/
theorem norm_sq_axisScaling_single (k₀ : κ) (s : ℝ) (v : EuclideanSpace ℝ κ) :
    ‖axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s v‖ ^ 2 =
      s ^ 2 * ‖v‖ ^ 2 + (1 - s ^ 2) * v k₀ ^ 2 := by
  rw [norm_sq_axisScaling (by simp), EuclideanSpace.inner_single_left, map_one, one_mul]

/-- For a coordinate axis, the inner product of the parts off the axis is multiplied by `s²`. -/
theorem sum_filter_ne_axisScaling_single_mul (k₀ : κ) (s : ℝ) (v w : EuclideanSpace ℝ κ) :
    ∑ k ∈ Finset.univ.filter (· ≠ k₀), axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s v k *
        axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s w k =
      s ^ 2 * ∑ k ∈ Finset.univ.filter (· ≠ k₀), v k * w k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [axisScaling_single_apply, axisScaling_single_apply, ite_eq_right (Finset.mem_filter.1 hk).2,
    ite_eq_right (Finset.mem_filter.1 hk).2]
  ring

end Coordinates
