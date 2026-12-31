/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The trace of a power of a `2 × 2` matrix

The trace of `A ^ n` is the `n`-th power sum of the two roots of the characteristic polynomial. It
follows from the recurrence `Matrix.trace_pow_add_two_fin_two` of Tau Ceti.
-/

public section

/-- If `a + b` is the trace and `a * b` the determinant of a `2 × 2` matrix `A`, then
`tr (A ^ n) = a ^ n + b ^ n`. -/
theorem Matrix.trace_pow_fin_two_of_add_of_mul {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} {a b : R} (hadd : a + b = A.trace) (hmul : a * b = A.det) :
    ∀ n : ℕ, (A ^ n).trace = a ^ n + b ^ n
  | 0 => by simp [one_add_one_eq_two]
  | 1 => by simp [hadd]
  | n + 2 => by
    rw [Matrix.trace_pow_add_two_fin_two, Matrix.trace_pow_fin_two_of_add_of_mul hadd hmul (n + 1),
      Matrix.trace_pow_fin_two_of_add_of_mul hadd hmul n, ← hadd, ← hmul]
    ring
