/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.SchurTest
import Mathlib.Tactic.Linarith

/-!
# The Schur test for positive semidefinite matrices

The Schur test bounds a quadratic form with nonnegative coefficients by the row sums. Here it is
stated as an inequality of matrices.

## Main results

* `Matrix.IsSymm.posSemidef_smul_one_sub_of_sum_le`: a symmetric matrix with nonnegative entries and
  row sums of at most `r` is at most `r` times the identity.
-/

public section

/-- **The Schur test for the Loewner order.** A symmetric matrix with nonnegative entries and row
sums of at most `r` is at most `r` times the identity. -/
theorem Matrix.IsSymm.posSemidef_smul_one_sub_of_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h0 : ∀ i j, 0 ≤ A i j) {r : ℝ} (hr : ∀ i, ∑ j, A i j ≤ r) :
    (r • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [Matrix.one_apply, eq_comm (a := i), hA.apply i j]
  · have h := Finset.sum_sum_mul_mul_le_of_sum_le (s := Finset.univ) (t := Finset.univ)
      (fun i _ j _ => h0 i j) (fun i _ => hr i)
      (fun j _ => (Finset.sum_congr rfl fun i _ => hA.apply j i).trans_le (hr j)) x x
    have e : x ⬝ᵥ A.mulVec x = ∑ i, ∑ j, A i j * x i * x j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : x ⬝ᵥ x = ∑ i, x i ^ 2 := Finset.sum_congr rfl fun i _ => (pow_two _).symm
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, e, e2]
    linarith
