/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Schur complement of one row and one column

Let `N` be a positive semidefinite matrix with one distinguished index, whose diagonal entry at this
index is `1`. Subtracting the product of the distinguished column and row leaves a positive
semidefinite matrix. For the matrix of the mean products of random variables, with the constant `1`
at the distinguished index, this says that a covariance matrix is positive semidefinite.

## Main results

* `Matrix.PosSemidef.sub_mul_of_option`
-/

public section

open scoped Matrix ComplexOrder

/-- **The Schur complement of one entry.** If `N` is positive semidefinite, its indices are the
elements of `κ` and one more index `none`, and `N none none = 1`, then the matrix
`N u v - N u none * N none v` on `κ` is positive semidefinite. -/
theorem Matrix.PosSemidef.sub_mul_of_option {κ 𝕜 : Type*} [Finite κ] [RCLike 𝕜]
    {N : Matrix (Option κ) (Option κ) 𝕜} (hN : N.PosSemidef) (h1 : N none none = 1) :
    (Matrix.of fun u v => N (some u) (some v) - N (some u) none * N none (some v)).PosSemidef := by
  have := Fintype.ofFinite κ
  classical
  have h := hN.submatrix (Sum.elim some fun _ : Unit => none)
  have hs (v : κ) : star (N (some v) none) = N none (some v) := hN.isHermitian.apply _ _
  have h2 : N.submatrix (Sum.elim some fun _ : Unit => none) (Sum.elim some fun _ => none) =
      Matrix.fromBlocks (Matrix.of fun u v => N (some u) (some v))
        (Matrix.of fun u (_ : Unit) => N (some u) none)
        (Matrix.of fun u (_ : Unit) => N (some u) none)ᴴ 1 := by
    ext (u | u) (v | v) <;> simp [h1, hs]
  have : Invertible (1 : Matrix Unit Unit 𝕜) := invertibleOne
  rw [h2, Matrix.PosDef.one.fromBlocks₂₂] at h
  convert h using 1
  ext u v
  simp [Matrix.mul_apply, hs]
