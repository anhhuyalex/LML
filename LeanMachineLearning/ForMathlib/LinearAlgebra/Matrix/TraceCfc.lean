/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# The trace of a function of a Hermitian matrix

## Main results

* `Matrix.IsHermitian.trace_cfc`: `Tr f(A) = ∑ i, f (eigenvalue i)`.
-/

public section

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- The trace of a function of a Hermitian matrix is the sum of the function over the
eigenvalues. -/
theorem trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (_root_.cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

end Matrix.IsHermitian
