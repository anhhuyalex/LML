/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# The matrix of a continuous bilinear form for a finite family of vectors

## Main results

* `ContinuousLinearMap.dotProduct_mulVec_apply_apply`: the quadratic form of the matrix
  `B (e k) (e l)` at `w` is the value of `B` at `∑ k, w k • e k`. The vectors `e k` need not be a
  basis.
-/

public section

/-- **A continuous bilinear form in coordinates:** for a finite family `e` of vectors, the quadratic
form of the matrix with the entries `B (e k) (e l)` at `w` is `B u u` with `u = ∑ k, w k • e k`. -/
theorem ContinuousLinearMap.dotProduct_mulVec_apply_apply {𝕜 E κ : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype κ]
    (B : E →L[𝕜] E →L[𝕜] 𝕜) (e : κ → E) (w : κ → 𝕜) :
    w ⬝ᵥ (Matrix.of fun k l => B (e k) (e l)).mulVec w =
      B (∑ k, w k • e k) (∑ k, w k • e k) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
