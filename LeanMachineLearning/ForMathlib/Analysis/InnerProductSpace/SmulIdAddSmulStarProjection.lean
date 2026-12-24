/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Scaling the orthogonal complement of a subspace

Let `K` be a subspace of an inner product space with an orthogonal projection. The linear map
`s • id + (1 - s) • K.starProjection` fixes `K` and multiplies the orthogonal complement of `K` by
`s`. This file has no definition for this map. The notation `orthogonalScaling[K, s]` stands for the
expression above.

## Main results

* `smul_id_add_smul_starProjection_of_mem`, `one_smul_id_add_smul_starProjection`: the map fixes
  `K`, and it is the identity for `s = 1`;
* `inner_smul_id_add_smul_starProjection_left`, `adjoint_smul_id_add_smul_starProjection`: the
  adjoint is the map with the conjugate factor;
* `norm_sq_smul_id_add_smul_starProjection`: the squared norm of the image of `z` is
  `‖s‖² ‖z‖² + (1 - ‖s‖²) ‖K.starProjection z‖²`;
* `norm_smul_id_add_smul_starProjection_le`: the map is a contraction for `‖s‖ ≤ 1`;
* `smul_id_add_smul_starProjection_comp`: the maps for one `K` compose by multiplying the factors;
* `norm_sq_smul_id_add_smul_starProjection_singleton`: the squared norm for the line of a unit
  vector;
* `smul_id_add_smul_starProjection_single_apply`: the coordinates for a coordinate axis of `ℝ^κ`.

The results for a general subspace hold over `ℝ` and `ℂ`. The results for a line are stated over
`ℝ`, since all their uses contain the square `⟪e, z⟫ ^ 2` of a real inner product.
-/

@[expose] public section

/-- The linear map that fixes the subspace `K` and multiplies its orthogonal complement by `s`. -/
scoped[InnerProductSpace] notation "orthogonalScaling[" K ", " s "]" =>
  (s • ContinuousLinearMap.id _ _ + (1 - s) • Submodule.starProjection K : _ →L[_] _)

open scoped InnerProductSpace

section Subspace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]

/-- The map is the identity for `s = 1`. -/
theorem one_smul_id_add_smul_starProjection :
    orthogonalScaling[K, (1 : 𝕜)] = ContinuousLinearMap.id 𝕜 E := by
  simp

/-- The adjoint is the map with the conjugate factor, in terms of inner products. -/
theorem inner_smul_id_add_smul_starProjection_left (s : 𝕜) (x z : E) :
    ⟪orthogonalScaling[K, s] x, z⟫_𝕜 = ⟪x, orthogonalScaling[K, starRingEnd 𝕜 s] z⟫_𝕜 := by
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    K.inner_starProjection_left_eq_right]

/-- The adjoint of the map for the factor `s` is the map for the conjugate factor. -/
theorem adjoint_smul_id_add_smul_starProjection [CompleteSpace E] (s : 𝕜) :
    (orthogonalScaling[K, s]).adjoint = orthogonalScaling[K, starRingEnd 𝕜 s] :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x z => by
    rw [inner_smul_id_add_smul_starProjection_left, RCLike.conj_conj]).symm

variable {K}

/-- The vectors of `K` are fixed. -/
theorem smul_id_add_smul_starProjection_of_mem (s : 𝕜) {e : E} (he : e ∈ K) :
    orthogonalScaling[K, s] e = e := by
  simp [Submodule.starProjection_eq_self_iff.2 he, ← add_smul]

/-- The inner product with a vector of `K` does not change. -/
theorem inner_smul_id_add_smul_starProjection_of_mem (s : 𝕜) {e : E} (he : e ∈ K) (z : E) :
    ⟪e, orthogonalScaling[K, s] z⟫_𝕜 = ⟪e, z⟫_𝕜 := by
  have h := inner_smul_id_add_smul_starProjection_left K (starRingEnd 𝕜 s) e z
  rwa [smul_id_add_smul_starProjection_of_mem _ he, RCLike.conj_conj, eq_comm] at h

variable (K)

/-- Two maps for the same subspace compose to the map with the product of the factors. -/
theorem smul_id_add_smul_starProjection_comp (s t : 𝕜) (z : E) :
    orthogonalScaling[K, s] (orthogonalScaling[K, t] z) = orthogonalScaling[K, s * t] z := by
  have h : K.starProjection (K.starProjection z) = K.starProjection z :=
    Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem z)
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, h]
  module

/-- The squared norm of the image. -/
theorem norm_sq_smul_id_add_smul_starProjection (s : 𝕜) (z : E) :
    ‖orthogonalScaling[K, s] z‖ ^ 2 =
      ‖s‖ ^ 2 * ‖z‖ ^ 2 + (1 - ‖s‖ ^ 2) * ‖K.starProjection z‖ ^ 2 := by
  have h1 : K.starProjection (orthogonalScaling[K, s] z) = K.starProjection z := by
    have h : K.starProjection (K.starProjection z) = K.starProjection z :=
      Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem z)
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, h]
    module
  have h2 : Kᗮ.starProjection (orthogonalScaling[K, s] z) = s • Kᗮ.starProjection z := by
    rw [Submodule.starProjection_orthogonal_val, h1, Submodule.starProjection_orthogonal_val]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
    module
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection _ K, h1, h2, norm_smul,
    Submodule.norm_sq_eq_add_norm_sq_starProjection z K]
  ring

/-- The map is a contraction for `‖s‖ ≤ 1`. -/
theorem norm_smul_id_add_smul_starProjection_le {s : 𝕜} (hs : ‖s‖ ≤ 1) (z : E) :
    ‖orthogonalScaling[K, s] z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  have h1 : 0 ≤ 1 - ‖s‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg s) hs)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le z) 2
  rw [norm_sq_smul_id_add_smul_starProjection]
  linarith only [mul_le_mul_of_nonneg_left h2 h1]

/-- The operator norm is at most one for `‖s‖ ≤ 1`. -/
theorem opNorm_smul_id_add_smul_starProjection_le_one {s : 𝕜} (hs : ‖s‖ ≤ 1) :
    ‖orthogonalScaling[K, s]‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
    (norm_smul_id_add_smul_starProjection_le K hs z).trans_eq (one_mul _).symm

variable {K}

/-- Subtracting a vector of `K` does not change the squared distance to `K`. -/
theorem norm_sq_sub_sub_norm_sq_starProjection_sub {c : E} (hc : c ∈ K) (z : E) :
    ‖z - c‖ ^ 2 - ‖K.starProjection (z - c)‖ ^ 2 = ‖z‖ ^ 2 - ‖K.starProjection z‖ ^ 2 := by
  have h : Kᗮ.starProjection (z - c) = Kᗮ.starProjection z := by
    simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.2 hc]
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (z - c) K, h,
    Submodule.norm_sq_eq_add_norm_sq_starProjection z K]
  ring

/-- **Points near a point of `K` after the scaling.** Let `S = s • id + (1 - s) • K.starProjection`.
If `z` is at distance at least `2 r` from the point `c` of `K`, then `S z` is at distance at least
`r` from it, or `‖s‖² ≤ 1 / 2`, `S z` is at distance at most `r` from it and `z` is at distance at
least `r` from `K`. -/
theorem le_dist_smul_id_add_smul_starProjection_or {s : 𝕜} {r : ℝ} (hr : 0 ≤ r) {c z : E}
    (hc : c ∈ K) (hz : 2 * r ≤ dist z c) :
    r ≤ dist (orthogonalScaling[K, s] z) c ∨
      ‖s‖ ^ 2 ≤ 1 / 2 ∧ dist (orthogonalScaling[K, s] z) c ≤ r ∧
        r ^ 2 ≤ ‖z‖ ^ 2 - ‖K.starProjection z‖ ^ 2 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [not_le] at h
  have hS : orthogonalScaling[K, s] z - c = orthogonalScaling[K, s] (z - c) := by
    rw [map_sub, smul_id_add_smul_starProjection_of_mem s hc]
  have h1 := norm_sq_smul_id_add_smul_starProjection K s (z - c)
  have h2 := norm_sq_sub_sub_norm_sq_starProjection_sub hc z
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le (z - c)) 2
  rw [← hS, ← dist_eq_norm, ← dist_eq_norm] at h1
  rw [← dist_eq_norm] at h2 h3
  have h4 : (2 * r) ^ 2 ≤ dist z c ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
  have h5 : dist (orthogonalScaling[K, s] z) c ^ 2 < r ^ 2 :=
    pow_lt_pow_left₀ h dist_nonneg two_ne_zero
  refine ⟨?_, h.le, ?_⟩
  · by_contra hs2
    nlinarith only [h1, h3, h4, h5, sq_nonneg (dist z c),
      mul_nonneg (sub_nonneg.2 (not_le.1 hs2).le) (sub_nonneg.2 h3)]
  · nlinarith only [h1, h2, h3, h4, h5, mul_nonneg (sq_nonneg ‖s‖) (sub_nonneg.2 h3)]

end Subspace

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}

/-- The norm of the projection to the line of a unit vector. -/
theorem norm_sq_starProjection_unit_singleton (he : ‖e‖ = 1) (z : E) :
    ‖(ℝ ∙ e).starProjection z‖ ^ 2 = ⟪e, z⟫_ℝ ^ 2 := by
  rw [Submodule.starProjection_unit_singleton ℝ he, norm_smul, he, mul_one, Real.norm_eq_abs,
    sq_abs]

/-- The square of the component along a unit vector is at most the square of the norm. -/
theorem sq_inner_le_norm_sq_of_norm_eq_one (he : ‖e‖ = 1) (z : E) : ⟪e, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← norm_sq_starProjection_unit_singleton he]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ℝ ∙ e).norm_starProjection_apply_le z) 2

/-- The map for the line of a unit vector. -/
theorem smul_id_add_smul_starProjection_singleton_apply (he : ‖e‖ = 1) (s : ℝ) (z : E) :
    orthogonalScaling[ℝ ∙ e, s] z = s • z + ((1 - s) * ⟪e, z⟫_ℝ) • e := by
  simp [Submodule.starProjection_unit_singleton ℝ he, smul_smul]

/-- The squared norm of the image for the line of a unit vector. -/
theorem norm_sq_smul_id_add_smul_starProjection_singleton (he : ‖e‖ = 1) (s : ℝ) (z : E) :
    ‖orthogonalScaling[ℝ ∙ e, s] z‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 + (1 - s ^ 2) * ⟪e, z⟫_ℝ ^ 2 := by
  rw [norm_sq_smul_id_add_smul_starProjection, norm_sq_starProjection_unit_singleton he,
    Real.norm_eq_abs, sq_abs]

/-- Subtracting a multiple of the unit vector `e` does not change the squared distance to its
line. -/
theorem norm_sq_sub_smul_sub_sq_inner (he : ‖e‖ = 1) (t : ℝ) (z : E) :
    ‖z - t • e‖ ^ 2 - ⟪e, z - t • e⟫_ℝ ^ 2 = ‖z‖ ^ 2 - ⟪e, z⟫_ℝ ^ 2 := by
  simpa only [norm_sq_starProjection_unit_singleton he] using
    norm_sq_sub_sub_norm_sq_starProjection_sub (K := ℝ ∙ e)
      (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self e)) z

end Line

section Coordinates

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For a coordinate axis, all the other coordinates are multiplied by `s`. -/
theorem smul_id_add_smul_starProjection_single_apply (k₀ : κ) (s : ℝ) (v : EuclideanSpace ℝ κ)
    (k : κ) :
    (orthogonalScaling[ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ), s] v : EuclideanSpace ℝ κ) k =
      if k = k₀ then v k else s * v k := by
  rw [smul_id_add_smul_starProjection_singleton_apply (by simp), EuclideanSpace.inner_single_left]
  by_cases hk : k = k₀
  · subst hk
    simp
    ring
  · simp [hk]

/-- The squared norm for a coordinate axis. -/
theorem norm_sq_smul_id_add_smul_starProjection_single (k₀ : κ) (s : ℝ) (v : EuclideanSpace ℝ κ) :
    ‖orthogonalScaling[ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ), s] v‖ ^ 2 =
      s ^ 2 * ‖v‖ ^ 2 + (1 - s ^ 2) * v k₀ ^ 2 := by
  rw [norm_sq_smul_id_add_smul_starProjection_singleton (by simp),
    EuclideanSpace.inner_single_left, map_one, one_mul]

/-- For a coordinate axis, the inner product of the parts off the axis is multiplied by `s²`. -/
theorem sum_filter_ne_smul_id_add_smul_starProjection_single_mul (k₀ : κ) (s : ℝ)
    (v w : EuclideanSpace ℝ κ) :
    ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        (orthogonalScaling[ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ), s] v : EuclideanSpace ℝ κ) k *
          (orthogonalScaling[ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ), s] w : EuclideanSpace ℝ κ) k =
      s ^ 2 * ∑ k ∈ Finset.univ.filter (· ≠ k₀), v k * w k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [smul_id_add_smul_starProjection_single_apply, smul_id_add_smul_starProjection_single_apply,
    ite_eq_right (Finset.mem_filter.1 hk).2, ite_eq_right (Finset.mem_filter.1 hk).2]
  ring

end Coordinates
