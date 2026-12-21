/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.Elliptope
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef

/-!
# Positive semidefinite matrices with constrained diagonal

Tau Ceti provides the **elliptope** `TauCeti.elliptope ι`, the set of real positive semidefinite
matrices with unit diagonal, with its description by Gram matrices of unit vectors and its
compactness (`TauCeti.Analysis.Matrix.Elliptope`). It also provides the Gram factorization
`Matrix.posSemidef_iff_exists_eq_gram` and the entry bounds `Matrix.PosSemidef.normSq_le` and
`Matrix.PosSemidef.norm_le_one_of_apply_self_eq_one`. This file adds three facts.

* `Matrix.posSemidef_iff_forall_finset`: a matrix whose index type can be infinite is positive
  semidefinite if and only if all its finite principal submatrices are.
* `Matrix.isCompact_setOf_posSemidef_diag_mem`: the positive semidefinite matrices whose diagonal
  entries lie in given compact sets form a compact set. The elliptope is the case of the sets `{1}`.
* `norm_le_one_of_inner_eq`: a kernel of scalar products of unit vectors in a real or complex
  inner product space takes values in the closed unit ball; `Matrix.abs_le_one_of_dotProduct_eq`
  is the case of dot products of real vectors.
-/

@[expose] public section

open Matrix Set
open scoped ComplexOrder

/-- **The Cauchy–Schwarz inequality for a kernel of scalar products of unit vectors**: if
`K a a' = ⟪c a, c a'⟫` in a real or complex inner product space and `K a a = 1`, then
`‖K a a'‖ ≤ 1`. -/
theorem norm_le_one_of_inner_eq {α 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {c : α → E} {K : α → α → 𝕜}
    (hc : ∀ a a', inner 𝕜 (c a) (c a') = K a a') (hK : ∀ a, K a a = 1) (a a' : α) :
    ‖K a a'‖ ≤ 1 := by
  have hnorm : ∀ a, ‖c a‖ = 1 := fun a => by
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), hc, hK, RCLike.one_re, Real.sqrt_one]
  simpa [hc, hnorm] using norm_inner_le_norm (𝕜 := 𝕜) (c a) (c a')

namespace Matrix

variable {ι : Type*}

section Compact

/-- A matrix, possibly infinite, is positive semidefinite if and only if all its finite principal
submatrices are positive semidefinite. -/
theorem posSemidef_iff_forall_finset {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    {M : Matrix ι ι R} :
    M.PosSemidef ↔ ∀ J : Finset ι, (Matrix.of fun i j : J => M i j).PosSemidef := by
  classical
  refine ⟨fun h J => h.submatrix Subtype.val, fun h => ⟨?_, fun x => ?_⟩⟩
  · ext i j
    exact (h {i, j}).isHermitian.apply ⟨i, by simp⟩ ⟨j, by simp⟩
  · have key (f : ι → R → R) : ((x.subtypeDomain (· ∈ x.support)).sum fun i xi => f i xi) =
        x.sum f := Finsupp.sum_subtypeDomain_index fun _ hi => hi
    refine ((h x.support).2 (x.subtypeDomain (· ∈ x.support))).trans_eq (Eq.trans ?_ (key _))
    exact congrArg _ (funext fun i => funext fun xi => key fun j xj => star xi * M i j * xj)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real or complex positive semidefinite matrices whose diagonal entries lie in given compact
sets form a compact set. The index type can be infinite. -/
theorem isCompact_setOf_posSemidef_diag_mem {B : ι → Set 𝕜} (hB : ∀ i, IsCompact (B i)) :
    IsCompact {M : Matrix ι ι 𝕜 | M.PosSemidef ∧ ∀ i, M i i ∈ B i} := by
  choose D hD using fun i => (hB i).isBounded.exists_norm_le
  have hbox : IsCompact (Set.pi univ fun i : ι => Set.pi univ fun j : ι =>
      Metric.closedBall (0 : 𝕜) (√(|D i| * |D j|))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ fun M hM i _ j _ => ?_
  · simp only [ofPred_and, ofPred_forall]
    exact isClosed_setOfPred_posSemidef.inter <| isClosed_iInter fun i =>
      (hB i).isClosed.preimage (continuous_id.matrix_elem i i)
  · have hle : ∀ i, RCLike.re (M i i) ≤ |D i| := fun i =>
      (RCLike.re_le_norm _).trans ((hD i _ (hM.2 i)).trans (le_abs_self _))
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le
      (((RCLike.normSq_eq_def' _).symm.trans_le (hM.1.normSq_le i j)).trans ?_)
    exact mul_le_mul (hle i) (hle j) (RCLike.nonneg_iff.1 hM.1.diag_nonneg).1 (abs_nonneg _)

end Compact

/-- **The Cauchy–Schwarz inequality for a kernel of dot products of unit vectors**: if
`K a a' = c a ⬝ᵥ c a'` and `K a a = 1`, then `|K a a'| ≤ 1`. The case of the Euclidean space of
`norm_le_one_of_inner_eq`. -/
theorem abs_le_one_of_dotProduct_eq {α κ : Type*} [Fintype κ] {c : α → κ → ℝ}
    {K : α → α → ℝ} (hc : ∀ a a', c a ⬝ᵥ c a' = K a a') (hK : ∀ a, K a a = 1) (a a' : α) :
    |K a a'| ≤ 1 := by
  simpa using norm_le_one_of_inner_eq (𝕜 := ℝ) (c := fun a => WithLp.toLp 2 (c a))
    (fun a a' => by rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, hc]) hK
    a a'

end Matrix
