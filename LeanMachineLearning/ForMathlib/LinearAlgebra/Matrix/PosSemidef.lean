/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-!
# Positive semidefinite matrices: dot-product Gram matrices and infinite arrays

Closedness of the positive semidefinite cone is Mathlib's `isClosed_setOfPred_posSemidef`.

* `Matrix.PosSemidef.sum_mul_mul_nonneg`: the quadratic form as a double sum `∑ᵢ ∑ⱼ vᵢ vⱼ Mᵢⱼ ≥ 0`.
* `Matrix.PosSemidef.mul_apply_le`, `Matrix.PosSemidef.sq_apply_le`: the Cauchy--Schwarz inequality
  `M i j * M j i ≤ M i i * M j j` for the entries.
* `Matrix.posSemidef_symm`: an infinite array all of whose finite principal submatrices are
  positive semidefinite is symmetric.
* `Matrix.posSemidef_comp`: if every finite principal submatrix of an infinite array is
  positive semidefinite, so is the array `(A (f l) (f l'))_{l, l'}` for any `f : ℕ → ℕ`.
* `Matrix.posSemidef_of_const_mul_dotProduct`: the matrix `(c ⬝ᵥ-Gram of v)`
  `(l, l') ↦ c * (v l ⬝ᵥ v l')` is positive semidefinite for `c ≥ 0`.  For the overlaps of
  spin configurations `c = N⁻¹`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {n : Type*}

/-- A positive semidefinite matrix over a commutative ring with trivial star (e.g. `ℝ`) has a
nonnegative quadratic form in the double-sum shape `∑ᵢ ∑ⱼ vᵢ vⱼ Mᵢⱼ`. -/
theorem PosSemidef.sum_mul_mul_nonneg {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] [Fintype n] {M : Matrix n n R} (hM : M.PosSemidef)
    (v : n → R) : 0 ≤ ∑ i, ∑ j, v i * v j * M i j := by
  have h := hM.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  refine le_of_le_of_eq h (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

open scoped ComplexOrder in
/-- **Cauchy--Schwarz for the entries** of a real or complex positive semidefinite matrix.  The
index type can be infinite. -/
theorem PosSemidef.mul_apply_le {𝕜 : Type*} [RCLike 𝕜] {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) (i j : n) : M i j * M j i ≤ M i i * M j j := by
  have h := (hM.submatrix ![i, j]).det_nonneg
  rw [det_fin_two] at h
  simpa using h

/-- **Cauchy--Schwarz for the entries** of a real positive semidefinite matrix. -/
theorem PosSemidef.sq_apply_le {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) :
    M i j ^ 2 ≤ M i i * M j j := by
  have h := hM.isHermitian.apply i j
  rw [star_trivial] at h
  simpa only [h, sq] using hM.mul_apply_le i j

/-- **Dot-product Gram matrices are positive semidefinite:** the matrix with entries
`c * (v l ⬝ᵥ v l')` is positive semidefinite whenever `0 ≤ c` (over any star-ordered commutative
ring with trivial star, e.g. `ℝ` or `ℚ`). -/
theorem posSemidef_of_const_mul_dotProduct {R : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [TrivialStar R] [Finite n] {κ : Type*} [Fintype κ]
    (v : n → κ → R) {c : R} (hc : 0 ≤ c) :
    (Matrix.of fun l l' => c * (v l ⬝ᵥ v l')).PosSemidef := by
  have h := (posSemidef_self_mul_conjTranspose (Matrix.of v)).smul hc
  convert h using 1
  ext l l'
  simp [Matrix.mul_apply, dotProduct]

/-- An infinite array all of whose finite principal submatrices are positive semidefinite is
symmetric (over any commutative ring with trivial star). -/
theorem posSemidef_symm {R : Type*} [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R]
    {A : ℕ → ℕ → R}
    (hA : ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef) (a b : ℕ) :
    A a b = A b a := by
  simpa using (hA (max a b + 1)).isHermitian.apply ⟨b, by omega⟩ ⟨a, by omega⟩

/-- **Reindexing an infinite array** along any `f : ℕ → ℕ` (e.g. a permutation) preserves the
positive semidefiniteness of all finite principal submatrices (over any star ring). -/
theorem posSemidef_comp {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    {A : ℕ → ℕ → R}
    (hA : ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef) (f : ℕ → ℕ) (k : ℕ) :
    (Matrix.of fun l l' : Fin k => A (f l) (f l')).PosSemidef := by
  set N := (Finset.univ.sup fun l : Fin k => f l) + 1 with hN
  have hlt : ∀ l : Fin k, f l < N := fun l =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun l : Fin k => f l) (Finset.mem_univ l))
  have h := (hA N).submatrix (fun l : Fin k => (⟨f l, hlt l⟩ : Fin N))
  exact h

end Matrix
