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
`K.orthogonalScaling s = s • id + (1 - s) • K.starProjection` fixes `K` and multiplies the
orthogonal complement of `K` by `s`.

## Main definitions

* `Submodule.orthogonalScaling`: this map, as a continuous linear map.

## Main results

* `Submodule.orthogonalScaling_of_mem`, `Submodule.orthogonalScaling_one`: the map fixes `K`, and it
  is the identity for `s = 1`;
* `Submodule.inner_orthogonalScaling_left`, `Submodule.adjoint_orthogonalScaling`: the adjoint is
  the map with the conjugate factor;
* `Submodule.norm_sq_orthogonalScaling`: the squared norm of the image of `z` is
  `‖s‖² ‖z‖² + (1 - ‖s‖²) ‖K.starProjection z‖²`;
* `Submodule.norm_orthogonalScaling_le`: the map is a contraction for `‖s‖ ≤ 1`;
* `Submodule.orthogonalScaling_comp_apply`: the maps for one `K` compose by multiplying the factors;
* `Submodule.norm_sq_orthogonalScaling_singleton`: the squared norm for the line of a unit vector;
* `Submodule.orthogonalScaling_single_apply`: the coordinates for a coordinate axis of `ℝ^κ`.

The results for a general subspace hold over `ℝ` and `ℂ`. The results for a line are stated over
`ℝ`, since all their uses contain the square `⟪e, z⟫ ^ 2` of a real inner product.
-/

@[expose] public section

open scoped InnerProductSpace

section Subspace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]

/-- **Scaling of the orthogonal complement**: the linear map that fixes the subspace `K` and
multiplies its orthogonal complement by `s`. -/
noncomputable def Submodule.orthogonalScaling (s : 𝕜) : E →L[𝕜] E :=
  s • ContinuousLinearMap.id 𝕜 E + (1 - s) • K.starProjection

/-- The scaling in terms of the identity and the orthogonal projection to `K`. -/
theorem Submodule.orthogonalScaling_def (s : 𝕜) :
    K.orthogonalScaling s = s • ContinuousLinearMap.id 𝕜 E + (1 - s) • K.starProjection := rfl

/-- The value of the scaling at a vector. -/
theorem Submodule.orthogonalScaling_apply (s : 𝕜) (z : E) :
    K.orthogonalScaling s z = s • z + (1 - s) • K.starProjection z := rfl

/-- The map is the identity for `s = 1`. -/
theorem Submodule.orthogonalScaling_one :
    K.orthogonalScaling (1 : 𝕜) = ContinuousLinearMap.id 𝕜 E := by
  simp [orthogonalScaling_def]

/-- The adjoint is the map with the conjugate factor, in terms of inner products. -/
theorem Submodule.inner_orthogonalScaling_left (s : 𝕜) (x z : E) :
    ⟪K.orthogonalScaling s x, z⟫_𝕜 = ⟪x, K.orthogonalScaling (starRingEnd 𝕜 s) z⟫_𝕜 := by
  simp [orthogonalScaling_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    K.inner_starProjection_left_eq_right]

/-- The adjoint of the map for the factor `s` is the map for the conjugate factor. -/
theorem Submodule.adjoint_orthogonalScaling [CompleteSpace E] (s : 𝕜) :
    (K.orthogonalScaling s).adjoint = K.orthogonalScaling (starRingEnd 𝕜 s) :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x z => by
    rw [inner_orthogonalScaling_left, RCLike.conj_conj]).symm

variable {K}

/-- The vectors of `K` are fixed. -/
theorem Submodule.orthogonalScaling_of_mem (s : 𝕜) {e : E} (he : e ∈ K) :
    K.orthogonalScaling s e = e := by
  simp [orthogonalScaling_apply, starProjection_eq_self_iff.2 he, ← add_smul]

/-- The inner product with a vector of `K` does not change. -/
theorem Submodule.inner_orthogonalScaling_of_mem (s : 𝕜) {e : E} (he : e ∈ K) (z : E) :
    ⟪e, K.orthogonalScaling s z⟫_𝕜 = ⟪e, z⟫_𝕜 := by
  have h := inner_orthogonalScaling_left K (starRingEnd 𝕜 s) e z
  rwa [orthogonalScaling_of_mem _ he, RCLike.conj_conj, eq_comm] at h

variable (K)

/-- Two maps for the same subspace compose to the map with the product of the factors. -/
theorem Submodule.orthogonalScaling_comp_apply (s t : 𝕜) (z : E) :
    K.orthogonalScaling s (K.orthogonalScaling t z) = K.orthogonalScaling (s * t) z := by
  have h : K.starProjection (K.starProjection z) = K.starProjection z :=
    starProjection_eq_self_iff.2 (K.starProjection_apply_mem z)
  simp only [orthogonalScaling_apply, map_add, map_smul, h]
  module

/-- The squared norm of the image. -/
theorem Submodule.norm_sq_orthogonalScaling (s : 𝕜) (z : E) :
    ‖K.orthogonalScaling s z‖ ^ 2 =
      ‖s‖ ^ 2 * ‖z‖ ^ 2 + (1 - ‖s‖ ^ 2) * ‖K.starProjection z‖ ^ 2 := by
  have h1 : K.starProjection (K.orthogonalScaling s z) = K.starProjection z := by
    have h : K.starProjection (K.starProjection z) = K.starProjection z :=
      starProjection_eq_self_iff.2 (K.starProjection_apply_mem z)
    simp only [orthogonalScaling_apply, map_add, map_smul, h]
    module
  have h2 : Kᗮ.starProjection (K.orthogonalScaling s z) = s • Kᗮ.starProjection z := by
    rw [starProjection_orthogonal_val, h1, starProjection_orthogonal_val,
      orthogonalScaling_apply]
    module
  have h3 : ‖K.orthogonalScaling s z‖ ^ 2 =
      ‖K.starProjection z‖ ^ 2 + (‖s‖ * ‖Kᗮ.starProjection z‖) ^ 2 := by
    rw [norm_sq_eq_add_norm_sq_starProjection _ K, h1, h2, norm_smul]
  rw [h3, norm_sq_eq_add_norm_sq_starProjection z K]
  ring

/-- The map is a contraction for `‖s‖ ≤ 1`. -/
theorem Submodule.norm_orthogonalScaling_le {s : 𝕜} (hs : ‖s‖ ≤ 1) (z : E) :
    ‖K.orthogonalScaling s z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  have h1 : 0 ≤ 1 - ‖s‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg s) hs)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le z) 2
  rw [norm_sq_orthogonalScaling]
  linarith only [mul_le_mul_of_nonneg_left h2 h1]

/-- The operator norm is at most one for `‖s‖ ≤ 1`. -/
theorem Submodule.opNorm_orthogonalScaling_le_one {s : 𝕜} (hs : ‖s‖ ≤ 1) :
    ‖K.orthogonalScaling s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
    (norm_orthogonalScaling_le K hs z).trans_eq (one_mul _).symm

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
theorem Submodule.le_dist_orthogonalScaling_or {s : 𝕜} {r : ℝ} (hr : 0 ≤ r) {c z : E}
    (hc : c ∈ K) (hz : 2 * r ≤ dist z c) :
    r ≤ dist (K.orthogonalScaling s z) c ∨
      ‖s‖ ^ 2 ≤ 1 / 2 ∧ dist (K.orthogonalScaling s z) c ≤ r ∧
        r ^ 2 ≤ ‖z‖ ^ 2 - ‖K.starProjection z‖ ^ 2 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [not_le] at h
  have hS : K.orthogonalScaling s z - c = K.orthogonalScaling s (z - c) := by
    rw [map_sub, orthogonalScaling_of_mem s hc]
  have h1 := norm_sq_orthogonalScaling K s (z - c)
  have h2 := norm_sq_sub_sub_norm_sq_starProjection_sub hc z
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le (z - c)) 2
  rw [← hS, ← dist_eq_norm, ← dist_eq_norm] at h1
  rw [← dist_eq_norm] at h2 h3
  have h4 : (2 * r) ^ 2 ≤ dist z c ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
  have h5 : dist (K.orthogonalScaling s z) c ^ 2 < r ^ 2 :=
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
  simp only [Submodule.starProjection_unit_singleton ℝ he, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs]

/-- The square of the component along a unit vector is at most the square of the norm. -/
theorem sq_inner_le_norm_sq_of_norm_eq_one (he : ‖e‖ = 1) (z : E) : ⟪e, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← norm_sq_starProjection_unit_singleton he]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ℝ ∙ e).norm_starProjection_apply_le z) 2

/-- The map for the line of a unit vector. -/
theorem Submodule.orthogonalScaling_singleton_apply (he : ‖e‖ = 1) (s : ℝ) (z : E) :
    (ℝ ∙ e).orthogonalScaling s z = s • z + ((1 - s) * ⟪e, z⟫_ℝ) • e := by
  simp [orthogonalScaling_apply, starProjection_unit_singleton ℝ he, smul_smul]

/-- The squared norm of the image for the line of a unit vector. -/
theorem Submodule.norm_sq_orthogonalScaling_singleton (he : ‖e‖ = 1) (s : ℝ) (z : E) :
    ‖(ℝ ∙ e).orthogonalScaling s z‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 + (1 - s ^ 2) * ⟪e, z⟫_ℝ ^ 2 := by
  rw [norm_sq_orthogonalScaling, norm_sq_starProjection_unit_singleton he,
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
theorem Submodule.orthogonalScaling_single_apply (k₀ : κ) (s : ℝ) (v : EuclideanSpace ℝ κ)
    (k : κ) :
    ((ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)).orthogonalScaling s v : EuclideanSpace ℝ κ) k =
      if k = k₀ then v k else s * v k := by
  rw [orthogonalScaling_singleton_apply (by simp), EuclideanSpace.inner_single_left]
  by_cases hk : k = k₀
  · subst hk
    simp
    ring
  · simp [hk]

/-- The squared norm for a coordinate axis. -/
theorem Submodule.norm_sq_orthogonalScaling_single (k₀ : κ) (s : ℝ) (v : EuclideanSpace ℝ κ) :
    ‖(ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)).orthogonalScaling s v‖ ^ 2 =
      s ^ 2 * ‖v‖ ^ 2 + (1 - s ^ 2) * v k₀ ^ 2 := by
  rw [norm_sq_orthogonalScaling_singleton (by simp),
    EuclideanSpace.inner_single_left, map_one, one_mul]

/-- For a coordinate axis, the inner product of the parts off the axis is multiplied by `s²`. -/
theorem Submodule.sum_filter_ne_orthogonalScaling_single_mul (k₀ : κ) (s : ℝ)
    (v w : EuclideanSpace ℝ κ) :
    ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        ((ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)).orthogonalScaling s v : EuclideanSpace ℝ κ) k *
          ((ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)).orthogonalScaling s w : EuclideanSpace ℝ κ) k =
      s ^ 2 * ∑ k ∈ Finset.univ.filter (· ≠ k₀), v k * w k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [orthogonalScaling_single_apply, orthogonalScaling_single_apply,
    ite_eq_right (Finset.mem_filter.1 hk).2, ite_eq_right (Finset.mem_filter.1 hk).2]
  ring

end Coordinates
