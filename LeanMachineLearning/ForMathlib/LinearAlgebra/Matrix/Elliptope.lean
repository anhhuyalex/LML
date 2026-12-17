/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef

/-!
# Gram factorizations and the elliptope

The **elliptope** `Matrix.elliptope ι` is the set of real positive semidefinite matrices with
unit diagonal (`X.PosSemidef ∧ ∀ i, X i i = 1`), i.e., correlation matrices. These are
precisely the Gram matrices `gram ℝ u` of families of unit vectors in `EuclideanSpace ℝ ι`. Since
every entry lies in `[-1, 1]`, the elliptope is closed and compact.

More generally, the positive semidefinite matrices whose diagonal entries lie in given compact sets
form a compact set (`Matrix.isCompact_setOf_posSemidef_diag_mem`). The index type can be infinite: a
matrix is positive semidefinite if and only if all its finite principal submatrices are
(`Matrix.posSemidef_iff_forall_finset`).

Adapted from `TauCeti/Analysis/Matrix/GramFactorization.lean` and `Elliptope.lean`.
-/

@[expose] public section

open Matrix Set
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

namespace Matrix

variable {ι : Type*}

section GramFactorization

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]

/-- A square matrix is positive semidefinite iff it has the form `Aᴴ * A` for a square
matrix `A`. -/
theorem posSemidef_iff_eq_conjTranspose_mul_self {B : Matrix n n 𝕜} :
    B.PosSemidef ↔ ∃ A : Matrix n n 𝕜, B = Aᴴ * A := by
  classical
  refine ⟨fun hB => ?_, fun ⟨A, hA⟩ => hA ▸ posSemidef_conjTranspose_mul_self A⟩
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  exact ⟨A, star_eq_conjTranspose A ▸ hA⟩

omit [Fintype n] in
/-- `Aᴴ * A` is the Gram matrix of the columns of `A` in `EuclideanSpace 𝕜 m`. -/
theorem conjTranspose_mul_self_eq_gram (A : Matrix m n 𝕜) :
    Aᴴ * A = gram 𝕜 fun j => WithLp.toLp 2 fun k => A k j := by
  ext i j
  rw [Matrix.mul_apply, gram_apply, EuclideanSpace.inner_toLp_toLp]
  simp only [conjTranspose_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- A square matrix is positive semidefinite iff it is the Gram matrix of a family of vectors in
`EuclideanSpace 𝕜 n`. -/
theorem posSemidef_iff_exists_eq_gram {B : Matrix n n 𝕜} :
    B.PosSemidef ↔ ∃ u : n → EuclideanSpace 𝕜 n, B = gram 𝕜 u := by
  refine ⟨fun hB => ?_, fun ⟨u, hu⟩ => hu ▸ posSemidef_gram 𝕜 u⟩
  obtain ⟨A, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hB
  exact ⟨fun j => WithLp.toLp 2 fun k => A k j, conjTranspose_mul_self_eq_gram A⟩

end GramFactorization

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

/-- The square of the norm of an entry of a real or complex positive semidefinite matrix is at most
the product of the two diagonal entries. -/
theorem PosSemidef.norm_sq_apply_le {M : Matrix ι ι 𝕜} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ RCLike.re (M i i) * RCLike.re (M j j) := by
  have h := hM.mul_apply_le i j
  rw [← hM.isHermitian.apply j i, RCLike.star_def, RCLike.mul_conj,
    ← hM.isHermitian.coe_re_apply_self i, ← hM.isHermitian.coe_re_apply_self j] at h
  exact_mod_cast h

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
    refine Real.le_sqrt_of_sq_le ((hM.1.norm_sq_apply_le i j).trans ?_)
    exact mul_le_mul (hle i) (hle j) (RCLike.nonneg_iff.1 hM.1.diag_nonneg).1 (abs_nonneg _)

end Compact

section Elliptope

variable (ι) in
/-- The **elliptope**: the set of real positive semidefinite matrices with unit diagonal. -/
def elliptope : Set (Matrix ι ι ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

theorem mem_elliptope_iff {X : Matrix ι ι ℝ} :
    X ∈ elliptope ι ↔ X.PosSemidef ∧ ∀ i, X i i = 1 :=
  Iff.rfl

/-- The Gram matrix of a family of unit vectors lies in the elliptope. -/
theorem gram_mem_elliptope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] {u : ι → E} (hu : ∀ i, ‖u i‖ = 1) : gram ℝ u ∈ elliptope ι :=
  ⟨posSemidef_gram ℝ u, fun i => by simp [hu]⟩

/-- The elliptope is closed in `Matrix ι ι ℝ`. -/
theorem isClosed_elliptope : IsClosed (elliptope ι) := by
  simp only [elliptope, ofPred_and, ofPred_forall]
  exact isClosed_setOfPred_posSemidef.inter <| isClosed_iInter fun i =>
    isClosed_eq (continuous_id.matrix_elem i i) continuous_const

/-- On a finite index set, the elliptope consists of the Gram matrices of families of unit
vectors in `EuclideanSpace ℝ ι`. -/
theorem mem_elliptope_iff_exists_eq_gram [Fintype ι] {X : Matrix ι ι ℝ} :
    X ∈ elliptope ι ↔ ∃ u : ι → EuclideanSpace ℝ ι, (∀ i, ‖u i‖ = 1) ∧ X = gram ℝ u := by
  refine ⟨fun ⟨hX, hdiag⟩ => ?_, fun ⟨u, hu, hX⟩ => hX ▸ gram_mem_elliptope hu⟩
  obtain ⟨u, rfl⟩ := posSemidef_iff_exists_eq_gram.mp hX
  refine ⟨u, fun i => ?_, rfl⟩
  have h := hdiag i
  rw [gram_apply, real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- Every entry of a real positive semidefinite matrix with unit diagonal lies in `[-1, 1]`. -/
theorem abs_apply_le_one_of_posSemidef_of_diag_eq_one {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hdiag : ∀ k, X k k = 1) (i j : ι) : |X i j| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  simpa only [hdiag, mul_one] using hX.sq_apply_le i j

/-- **The Cauchy–Schwarz inequality for a kernel of scalar products of unit vectors**: if
`K a a' = c a ⬝ᵥ c a'` and `K a a = 1`, then `|K a a'| ≤ 1`. -/
theorem abs_le_one_of_dotProduct_eq {α κ : Type*} [Finite α] [Fintype κ] {c : α → κ → ℝ}
    {K : α → α → ℝ} (hc : ∀ a a', c a ⬝ᵥ c a' = K a a') (hK : ∀ a, K a a = 1) (a a' : α) :
    |K a a'| ≤ 1 :=
  abs_apply_le_one_of_posSemidef_of_diag_eq_one (X := Matrix.of K)
    (by simpa [hc] using posSemidef_of_const_mul_dotProduct c zero_le_one) hK a a'

/-- The elliptope is compact: this is `isCompact_setOf_posSemidef_diag_mem` with the set `{1}` for
every diagonal entry. -/
theorem isCompact_elliptope : IsCompact (elliptope ι) :=
  isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ => {1}) fun _ => isCompact_singleton

end Elliptope

end Matrix
