/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order

/-!
# The entrywise product is monotone on positive semidefinite matrices

By the Schur product theorem the entrywise product of positive semidefinite matrices is positive
semidefinite. So it is monotone on positive semidefinite matrices, where `A ≤ B` means that `B - A`
is positive semidefinite.

## Main results

* `Matrix.PosSemidef.hadamard_sub_hadamard`: if `0 ≤ A ≤ B`, `C ≤ D` and `0 ≤ D`, then
  `A ⊙ C ≤ B ⊙ D`.
* `Matrix.PosSemidef.inv_smul_hadamard_self_sub`: if `ζ C ≤ B` and `0 < δ ≤ ζ`, then
  `C ⊙ C ≤ δ⁻² B ⊙ B` and `B ⊙ C ≤ δ⁻¹ B ⊙ B`.
* `Matrix.PosSemidef.sq_sub_sq_mul_star_sq`: if `m m* ≤ M`, then the same holds for the entrywise
  squares.
-/

public section

open scoped Matrix ComplexOrder

/-- **The entrywise product is monotone on positive semidefinite matrices.** The inequalities
`0 ≤ A ≤ B`, `C ≤ D` and `0 ≤ D` are stated with `PosSemidef`, so the index type can be infinite. -/
theorem Matrix.PosSemidef.hadamard_sub_hadamard {ι 𝕜 : Type*} [RCLike 𝕜] {A B C D : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hD : D.PosSemidef) (hAB : (B - A).PosSemidef) (hCD : (D - C).PosSemidef) :
    (B ⊙ D - A ⊙ C).PosSemidef := by
  convert (hAB.hadamard hD).add (hA.hadamard hCD) using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, hadamard_apply]
  ring

/-- If `ζ C ≤ B` for positive semidefinite matrices and `0 < δ ≤ ζ`, then the entrywise products
satisfy `C ⊙ C ≤ δ⁻² B ⊙ B` and `B ⊙ C ≤ δ⁻¹ B ⊙ B`. -/
theorem Matrix.PosSemidef.inv_smul_hadamard_self_sub {ι : Type*} {B C : Matrix ι ι ℝ} {δ ζ : ℝ}
    (hC : C.PosSemidef) (h : (B - ζ • C).PosSemidef) (hδ : 0 < δ) (hδζ : δ ≤ ζ) :
    ((δ⁻¹ ^ 2) • (B ⊙ B) - C ⊙ C).PosSemidef ∧
      (δ⁻¹ • (B ⊙ B) - B ⊙ C).PosSemidef := by
  have h1 : (B - δ • C).PosSemidef := by
    convert h.add (hC.smul (sub_nonneg.2 hδζ)) using 1
    module
  have h2 : (δ⁻¹ • B - C).PosSemidef := by
    convert h1.smul (inv_nonneg.2 hδ.le) using 1
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  have hδB : (δ⁻¹ • B).PosSemidef := by simpa using h2.add hC
  have hB : B.PosSemidef := by
    simpa [smul_smul, hδ.ne'] using hδB.smul hδ.le
  constructor
  · convert hC.hadamard_sub_hadamard hδB h2 h2 using 2
    ext i j
    simp only [Matrix.smul_apply, hadamard_apply, smul_eq_mul]
    ring
  · convert hB.hadamard_sub_hadamard hδB (B := B) (by simpa using PosSemidef.zero) h2 using 2
    ext i j
    simp only [Matrix.smul_apply, hadamard_apply, smul_eq_mul]
    ring

/-- If `m m* ≤ M` in the order of positive semidefinite matrices, then the same inequality holds for
the entrywise squares of `M` and `m`. The matrix `M` is then positive semidefinite itself. -/
theorem Matrix.PosSemidef.sq_sub_sq_mul_star_sq {κ 𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix κ κ 𝕜} {m : κ → 𝕜} (h : (M - Matrix.vecMulVec m (star m)).PosSemidef) :
    (Matrix.of fun u v => M u v ^ 2 - m u ^ 2 * star (m v) ^ 2).PosSemidef := by
  have hM : M.PosSemidef := by
    simpa using h.add (Matrix.posSemidef_vecMulVec_self_star m)
  convert (Matrix.posSemidef_vecMulVec_self_star m).hadamard_sub_hadamard hM h h using 1
  ext u v
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  ring
