/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# The norm and the largest eigenvalues of a positive operator as suprema

The norm of a positive operator and the sum of its `k` largest eigenvalues are suprema of functions
that are additive in the operator. The sum of the `k` largest singular values is Tau Ceti's
`LinearMap.kyFanSum`. For a positive operator the singular values are the eigenvalues, see
`LinearMap.IsPositive.eigenvalues_eq_singularValues`.

## Main results

* `ContinuousLinearMap.IsPositive.isLUB_rayleighQuotient`: the norm, in any inner product space.
* `LinearMap.IsPositive.isLUB_sum_re_inner_kyFanSum`: the `k` largest eigenvalues.
* `LinearMap.lipschitzWith_kyFanSum`: they depend on the operator in a Lipschitz way.
* `LinearMap.singularValues_adjoint_comp_self`, `LinearMap.kyFanSum_adjoint_comp_self`: the
  operators `A† A` and `A A†`.
* `Matrix.kyFanSum_gram`: the `k` largest eigenvalues of a Gram matrix.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 12.12.
-/

public section

open Set Module RCLike
open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The norm of a positive operator is the supremum of its Rayleigh quotients. -/
theorem ContinuousLinearMap.IsPositive.isLUB_rayleighQuotient {A : E →L[𝕜] E}
    (hA : A.IsPositive) : IsLUB (range A.rayleighQuotient) ‖A‖ := by
  have h (x : E) : |A.rayleighQuotient x| = A.rayleighQuotient x :=
    abs_of_nonneg (div_nonneg (hA.re_inner_nonneg_left x) (sq_nonneg _))
  rw [A.norm_eq_iSup_rayleighQuotient hA.isSymmetric]
  simpa only [h] using isLUB_ciSup A.bddAbove_rayleighQuotient

namespace LinearMap

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- The singular values of `A† A` are the squares of the singular values of `A`. -/
theorem singularValues_adjoint_comp_self (A : E →ₗ[𝕜] F) (i : ℕ) :
    (adjoint A ∘ₗ A).singularValues i = A.singularValues i ^ 2 := by
  rcases lt_or_ge i (finrank 𝕜 E) with hi | hi
  · rw [A.sq_singularValues_of_lt rfl hi]
    exact (A.isPositive_adjoint_comp_self.eigenvalues_eq_singularValues rfl ⟨i, hi⟩).symm
  · rw [singularValues_of_finrank_le _ hi, singularValues_of_finrank_le _ hi, sq, zero_mul]

/-- The sum of the `k` largest singular values is the same for `A† A` and for `A A†`. -/
theorem kyFanSum_adjoint_comp_self (A : E →ₗ[𝕜] F) (k : ℕ) :
    (adjoint A ∘ₗ A).kyFanSum k = (A ∘ₗ adjoint A).kyFanSum k := by
  have h := (adjoint A).singularValues_adjoint_comp_self
  rw [adjoint_adjoint, singularValues_adjoint] at h
  simp only [kyFanSum_def, singularValues_adjoint_comp_self, h]

/-- **Ky Fan's maximum principle** as a supremum. The sum of the `k` largest singular values of a
positive operator, that is, of its `k` largest eigenvalues, is the supremum of the sums
`∑ i, ⟪v i, A (v i)⟫` over the orthonormal families of `k` vectors. If `k` is larger than the
dimension, then the families have as many vectors as the dimension. -/
theorem IsPositive.isLUB_sum_re_inner_kyFanSum {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (k : ℕ) :
    IsLUB (Set.range fun v : {v : Fin (min k (finrank 𝕜 E)) → E // Orthonormal 𝕜 v} ↦
      ∑ i, re ⟪v.val i, A (v.val i)⟫_𝕜) (A.kyFanSum k) := by
  have hk : A.kyFanSum k = A.kyFanSum (min k (finrank 𝕜 E)) := by
    refine le_antisymm ?_ (A.kyFanSum_mono (min_le_left _ _))
    rw [← A.kyFanSum_min_finrank_range]
    exact A.kyFanSum_mono (min_le_min_left k (Submodule.finrank_le _))
  rw [hk]
  obtain ⟨v, hv, h⟩ := hA.exists_orthonormal_sum_re_inner_eq_kyFanSum (min_le_right k _)
  refine IsGreatest.isLUB ⟨⟨⟨v, hv⟩, h⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  simpa using A.sum_re_inner_apply_le_kyFanSum w.val w.val w.property w.property

/-- The sum of the `k` largest singular values is a `k`-Lipschitz function of the operator. -/
theorem lipschitzWith_kyFanSum (k : ℕ) :
    LipschitzWith k fun A : E →L[𝕜] F ↦ (A : E →ₗ[𝕜] F).kyFanSum k := by
  refine LipschitzWith.of_le_add_mul _ fun A B ↦ ?_
  have h := (B : E →ₗ[𝕜] F).kyFanSum_add_le (A - B : E →L[𝕜] F) k
  rw [← ContinuousLinearMap.toLinearMap_add, add_sub_cancel] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [kyFanSum_def, dist_eq_norm]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
    singularValues_le_of_norm_apply_le (norm_nonneg (A - B)) (A - B).le_opNorm i).trans_eq ?_
  simp

end LinearMap

open LinearMap in
/-- The sum of the `k` largest eigenvalues of the Gram matrix of the vectors `x i` is the sum of the
`k` largest eigenvalues of the operator `∑ i, x i ⊗ x i`. -/
theorem Matrix.kyFanSum_gram [FiniteDimensional 𝕜 E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) (k : ℕ) : (Matrix.toEuclideanLin (gram 𝕜 x)).kyFanSum k =
      ((∑ i, InnerProductSpace.rankOne 𝕜 (x i) (x i) : E →L[𝕜] E) : E →ₗ[𝕜] E).kyFanSum k := by
  let A : EuclideanSpace 𝕜 ι →ₗ[𝕜] E :=
    Fintype.linearCombination 𝕜 x ∘ₗ (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap
  have hA (c : EuclideanSpace 𝕜 ι) : A c = ∑ i, c i • x i := by
    simp [A, Fintype.linearCombination_apply]
  have hA' (y : E) (i : ι) : adjoint A y i = ⟪x i, y⟫_𝕜 := by
    have h := adjoint_inner_right A (EuclideanSpace.single i (1 : 𝕜)) y
    simpa [EuclideanSpace.inner_single_left, hA] using h
  convert A.kyFanSum_adjoint_comp_self k using 2
  · ext c i
    simp [hA, hA', Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, mul_comm]
  · ext y
    simp [hA, hA']
