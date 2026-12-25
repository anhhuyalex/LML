/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# A positive semidefinite inner inverse of a positive semidefinite matrix

For a positive semidefinite matrix `A` there is a positive semidefinite `B` with `A * B * A = A`:
apply the function `x ↦ x⁻¹` (with `0⁻¹ = 0`) to the eigenvalues of `A`. This `B` is the
Moore–Penrose inverse of `A`.

## Main result

* `Matrix.PosSemidef.exists_posSemidef_mul_mul_eq_self`
-/

@[expose] public section

namespace Matrix

open scoped MatrixOrder ComplexOrder

/-- **A positive semidefinite matrix has a positive semidefinite inner inverse.** -/
theorem PosSemidef.exists_posSemidef_mul_mul_eq_self {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) : ∃ B : Matrix n n 𝕜, B.PosSemidef ∧ A * B * A = A := by
  classical
  have hsa : IsSelfAdjoint A := hA.isHermitian
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
    Matrix.finite_real_spectrum.continuousOn f
  have hpos : 0 ≤ cfc (fun x : ℝ => x⁻¹) A :=
    cfc_nonneg fun x hx => inv_nonneg.2 (spectrum_nonneg_of_nonneg hA.nonneg hx)
  refine ⟨cfc (fun x : ℝ => x⁻¹) A, nonneg_iff_posSemidef.1 hpos, ?_⟩
  calc A * cfc (fun x : ℝ => x⁻¹) A * A
      = cfc (fun x : ℝ => x) A * cfc (fun x : ℝ => x⁻¹) A * cfc (fun x : ℝ => x) A := by
        rw [cfc_id' ℝ A]
    _ = cfc (fun x : ℝ => x * x⁻¹ * x) A := by
        rw [← cfc_mul _ _ A (hcont _) (hcont _), ← cfc_mul _ _ A (hcont _) (hcont _)]
    _ = A := by simp only [mul_inv_mul_cancel, cfc_id' ℝ A]

end Matrix
