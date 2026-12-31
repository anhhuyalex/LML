/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.RandomProjection.FiniteSet

/-!
# The Johnson–Lindenstrauss lemma in an inner product space

Tau Ceti has the lemma for finitely many vectors of `ℝ^n` and the squares of the distances. Here the
points are in any real inner product space, and the bounds are for the distances.

## Main results

* `exists_continuousLinearMap_forall_norm_sub_le`: the lemma.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.3.
* W. B. Johnson, J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert space*,
  Contemp. Math. 26 (1984).
-/

public section

/-- **The Johnson–Lindenstrauss lemma** (van Handel, Problem 5.3): let `x i`, `i ∈ ι`, be finitely
many points of a real inner product space `H`, let `ε > 0` and
`|m| ≥ 4 log |ι| / (ε² / 2 - ε³ / 3)`. Then a linear map `T : H → ℝ^m` changes all distances of the
points by a factor between `1 - ε` and `1 + ε`. -/
theorem exists_continuousLinearMap_forall_norm_sub_le {ι m H : Type*} [Fintype ι] [Fintype m]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : ι → H) {ε : ℝ} (hε : 0 < ε)
    (hk : 4 * Real.log (Fintype.card ι) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ Fintype.card m) :
    ∃ T : H →L[ℝ] EuclideanSpace ℝ m, ∀ i j, (1 - ε) * ‖x i - x j‖ ≤ ‖T (x i) - T (x j)‖ ∧
      ‖T (x i) - T (x j)‖ ≤ (1 + ε) * ‖x i - x j‖ := by
  -- coordinates in the span of the points
  let V := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let b := stdOrthonormalBasis ℝ V
  let Q : H →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L V.orthogonalProjectionOnto
  have hQ (i j : ι) : ‖Q (x i - x j)‖ = ‖x i - x j‖ := by
    have hmem : x i - x j ∈ V := sub_mem (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.subset_span ⟨j, rfl⟩)
    change ‖b.repr (V.orthogonalProjectionOnto (x i - x j))‖ = _
    rw [LinearIsometryEquiv.norm_map, ← Submodule.norm_coe, ← Submodule.starProjection_apply,
      Submodule.starProjection_eq_self_iff.2 hmem]
  obtain ⟨L, hL⟩ := TauCeti.Probability.exists_jl_embedding (m := m) (fun i ↦ (Q (x i)).ofLp) hε hk
  refine ⟨(Matrix.toEuclideanLin L).toContinuousLinearMap ∘L Q, fun i j ↦ ?_⟩
  have h : (1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖Matrix.toEuclideanLin L (Q (x i - x j))‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin L (Q (x i - x j))‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2 := by
    rw [← hQ i j, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, map_sub]
    exact hL i j
  rw [← map_sub, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  have h0 := norm_nonneg (x i - x j)
  constructor
  · -- if `ε < 1`, then `(1 - ε)² ≤ 1 - ε`
    obtain hε1 | hε1 := le_total 1 ε
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h0).trans (norm_nonneg _)
    · refine (sq_le_sq₀ (mul_nonneg (by linarith) h0) (norm_nonneg _)).1 ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)).trans h.1
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow]
    exact h.2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
