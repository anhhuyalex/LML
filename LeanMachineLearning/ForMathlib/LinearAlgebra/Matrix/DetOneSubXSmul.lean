/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.Derivation.Determinant

/-!
# The logarithmic derivative of `det (1 - X A)`

## Main results

* `Matrix.derivative_det_one_sub_X_smul`: over any commutative ring, the formal derivative of
  `det (1 - X A)` is `-det (1 - X A) * ∑ k, tr (A ^ (k + 1)) X ^ k`. This is Newton's identity
  between the traces of the powers of `A` and the coefficients of its characteristic polynomial.
-/

public section

open PowerSeries

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R)

/-- **Newton's identity** for the characteristic power series `det (1 - X A)`. -/
theorem derivative_det_one_sub_X_smul :
    derivative (R := R) (1 - (X : R⟦X⟧) • A.map C).det =
      -((1 - (X : R⟦X⟧) • A.map C).det * mk fun k ↦ (A ^ (k + 1)).trace) := by
  set M : Matrix n n R⟦X⟧ := 1 - (X : R⟦X⟧) • A.map C with hM
  set B : Matrix n n R⟦X⟧ := of fun i j ↦ mk fun k ↦ (A ^ k) i j with hB
  have hMB : M * B = 1 := by
    refine Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ ?_
    rw [hM, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub]
    cases k with
    | zero =>
      by_cases h : i = j <;> simp [hB, h, Matrix.one_apply]
    | succ k =>
      rw [coeff_succ_X_mul, Matrix.mul_apply, map_sum]
      simp [hB, Matrix.one_apply, pow_succ', Matrix.mul_apply, apply_ite (coeff (R := R) (k + 1))]
  have hadj : M.adjugate = M.det • B := by
    rw [← Matrix.mul_one M.adjugate, ← hMB, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul]
  have hD : M.map (derivative (R := R)) = -A.map C := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j <;> simp [hM, h]
  have htr : (B * A.map C).trace = mk fun k ↦ (A ^ (k + 1)).trace := by
    refine PowerSeries.ext fun k ↦ ?_
    simp [hB, trace, pow_succ, Matrix.mul_apply]
  rw [(derivative (R := R)).leibniz_det, hD, hadj, Matrix.smul_mul, trace_smul, Matrix.mul_neg,
    trace_neg, htr, smul_eq_mul, mul_neg]

end Matrix
