/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.Idempotents

/-!
# Powers of a combination of orthogonal idempotents

The powers of `∑ i, c i • e i`, for a complete family of orthogonal idempotents `e`, are obtained by
taking the powers of the coefficients: the functional calculus of a diagonalizable element.
-/

public section

/-- **The powers of a spectral decomposition**: for complete orthogonal idempotents `e i`,
`(∑ i, c i • e i) ^ n = ∑ i, c i ^ n • e i`. -/
theorem CompleteOrthogonalIdempotents.sum_smul_pow {R A I : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Fintype I] {e : I → A} (he : CompleteOrthogonalIdempotents e) (c : I → R)
    (n : ℕ) : (∑ i, c i • e i) ^ n = ∑ i, c i ^ n • e i := by
  classical
  induction n with
  | zero => simp [he.complete]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [he.toOrthogonalIdempotents.mul_eq, smul_smul, pow_succ, mul_comm]
