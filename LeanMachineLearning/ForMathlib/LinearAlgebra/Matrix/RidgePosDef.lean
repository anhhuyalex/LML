/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order

/-!
# Positive definiteness of a ridge matrix

A positive multiple of the identity plus a positive semidefinite matrix is positive definite. Tau
Ceti has this for `Q + c` in `Matrix.PosSemidef.posDef_add_smul_one`. Posterior covariances and
ridge resolvents have the forms `c + Q` and `1 + β Q`, often with a Gram matrix `Q = Aᵀ A`.

## Main results

* `Matrix.PosSemidef.posDef_smul_one_add`, `Matrix.PosSemidef.posDef_one_add_smul`: the two forms.
* `Matrix.posDef_smul_one_add_mul_transpose`, `Matrix.posDef_one_add_smul_transpose_mul`: these
  forms for a real Gram matrix.
-/

public section

namespace Matrix

variable {n m : Type*} [DecidableEq n] {Q : Matrix n n ℝ}

/-- `c + Q` is positive definite for `c > 0` and a positive semidefinite matrix `Q`. -/
theorem PosSemidef.posDef_smul_one_add (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (c • 1 + Q).PosDef :=
  (PosDef.one.smul hc).add_posSemidef hQ

/-- `1 + β Q` is positive definite for `β ≥ 0` and a positive semidefinite matrix `Q`. -/
theorem PosSemidef.posDef_one_add_smul (hQ : Q.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) :
    (1 + β • Q).PosDef :=
  PosDef.one.add_posSemidef (hQ.smul hβ)

variable [Fintype m]

/-- `c + A Aᵀ` is positive definite for `c > 0` and a real matrix `A`. -/
theorem posDef_smul_one_add_mul_transpose (A : Matrix n m ℝ) {c : ℝ} (hc : 0 < c) :
    (c • 1 + A * Aᵀ).PosDef :=
  PosSemidef.posDef_smul_one_add (by simpa using posSemidef_self_mul_conjTranspose A) hc

/-- `1 + β Aᵀ A` is positive definite for `β ≥ 0` and a real matrix `A`. -/
theorem posDef_one_add_smul_transpose_mul (A : Matrix m n ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (1 + β • (Aᵀ * A)).PosDef :=
  PosSemidef.posDef_one_add_smul (by simpa using posSemidef_conjTranspose_mul_self A) hβ

end Matrix
