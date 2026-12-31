/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products of a family of matrices

For matrices `U i`, one for each `i` in a finite type, the numbers `∏ i, U i (x i) (k i)` are the
entries of a matrix whose rows and columns are indexed by functions. It is the Kronecker product of
the family.

## Main results

* `Matrix.piProd_mul_transpose_eq_one`: the product of orthogonal matrices is orthogonal.
* `Matrix.sum_prod_ite_eq_piProd_mul_diagonal`: it diagonalizes a sum of matrices that act on
  different factors, and the eigenvalues are added.
-/

public section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ι → Type*} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {R : Type*} [CommRing R]
  {U : ∀ i, Matrix (n i) (m i) R}

omit [∀ i, Fintype (n i)] [∀ i, DecidableEq (m i)] in
/-- **The product of a family of matrices with `U i * (U i)ᵀ = 1`** has the same property. The entry
of the product at `(x, k)` is `∏ i, U i (x i) (k i)`. -/
theorem piProd_mul_transpose_eq_one (hU : ∀ i, U i * (U i)ᵀ = 1) :
    (Matrix.of fun (x : ∀ i, n i) (k : ∀ i, m i) => ∏ i, U i (x i) (k i)) *
      (Matrix.of fun (x : ∀ i, n i) (k : ∀ i, m i) => ∏ i, U i (x i) (k i))ᵀ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i k => U i (x i) k * U i (y i) k]
  have h (i : ι) : ∑ k, U i (x i) k * U i (y i) k = if x i = y i then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hU i) (x i)) (y i)
  simp only [h, Matrix.one_apply, funext_iff, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ, true_implies]

omit [∀ i, Fintype (n i)] in
/-- **Diagonalization of a sum of matrices that act on different factors of a product:** if
`A i = U i diag(l i) (U i)ᵀ` and `U i * (U i)ᵀ = 1`, then the product of the matrices `U i`
diagonalizes the sum over `i` of the product of `A i` with the identity matrices of the other
factors, and the diagonal entries are `∑ i, l i (k i)`. -/
theorem sum_prod_ite_eq_piProd_mul_diagonal (hU : ∀ i, U i * (U i)ᵀ = 1) {l : ∀ i, m i → R}
    {A : ∀ i, Matrix (n i) (n i) R} (hA : ∀ i, A i = U i * diagonal (l i) * (U i)ᵀ) :
    (Matrix.of fun x y : ∀ i, n i =>
      ∑ i, ∏ j, if j = i then A j (x j) (y j) else if x j = y j then 1 else 0) =
      (Matrix.of fun (x : ∀ i, n i) (k : ∀ i, m i) => ∏ i, U i (x i) (k i)) *
        diagonal (fun k => ∑ i, l i (k i)) *
        (Matrix.of fun (x : ∀ i, n i) (k : ∀ i, m i) => ∏ i, U i (x i) (k i))ᵀ := by
  ext x y
  have h (i : ι) : ∑ k, U i (x i) k * U i (y i) k = if x i = y i then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hU i) (x i)) (y i)
  have hA' (i : ι) : A i (x i) (y i) = ∑ k, U i (x i) k * l i k * U i (y i) k := by
    rw [hA i, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 (j : ι) : (if j = i then A j (x j) (y j) else if x j = y j then 1 else 0) =
      ∑ k, U j (x j) k * (if j = i then l j k else 1) * U j (y j) k := by
    by_cases hj : j = i <;> simp [hj, hA', h]
  simp only [h2]
  rw [Fintype.prod_sum fun j k => U j (x j) k * (if j = i then l j k else 1) * U j (y j) k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

end Matrix
