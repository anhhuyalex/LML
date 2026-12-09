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

/-!
# Gram factorizations and the elliptope

The **elliptope** `Matrix.elliptope ι` is the set of real positive semidefinite matrices with
unit diagonal (`X.PosSemidef ∧ ∀ i, X i i = 1`), i.e., correlation matrices. These are
precisely the Gram matrices `gram ℝ u` of families of unit vectors in `EuclideanSpace ℝ ι`. Since
every entry lies in `[-1, 1]`, the elliptope is closed and compact.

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
  let idx : Fin 2 → ι := ![i, j]
  have hsub : (X.submatrix idx idx).PosSemidef := hX.submatrix idx
  let s : ℝ := if 0 ≤ X i j then 1 else -1
  let x : Fin 2 → ℝ := ![1, -s]
  have hnn : 0 ≤ star x ⬝ᵥ (X.submatrix idx idx) *ᵥ x :=
    hsub.dotProduct_mulVec_nonneg x
  have hsym : X j i = X i j := by
    have := congr_fun (congr_fun hX.isHermitian.eq i) j
    simpa using this
  have hquad : star x ⬝ᵥ (X.submatrix idx idx) *ᵥ x =
      1 - 2 * s * X i j + s ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, submatrix_apply,
      x, idx, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, hsym]
    ring
  dsimp only [s] at hquad
  split_ifs at hquad with h
  · rw [hquad] at hnn
    rw [abs_of_nonneg h]
    linarith
  · rw [hquad] at hnn
    rw [abs_of_neg (not_le.1 h)]
    linarith

/-- The elliptope is compact: it is closed and all entries lie in `[-1, 1]`. -/
theorem isCompact_elliptope : IsCompact (elliptope ι) := by
  have hK : IsCompact (Set.pi univ fun _ : ι => Set.pi univ fun _ : ι => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_elliptope fun X hX i _ j _ => abs_le.1 ?_
  exact abs_apply_le_one_of_posSemidef_of_diag_eq_one hX.1 hX.2 i j

end Elliptope

end Matrix
