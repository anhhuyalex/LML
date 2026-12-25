/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# The linear pencil method

Traces of products of inverses are mixed derivatives of the log determinant of an affine family of
matrices.

## Main results

* `Matrix.hasDerivAt_deriv_log_det_add_smul_add_smul`: the mixed derivative of
  `log det (A + s P + t Q)` at `0` is `- tr (A⁻¹ Q A⁻¹ P)`.
* `Matrix.hasDerivAt_deriv_log_det_fromBlocks`: the pencil of the random features model.

## References

* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 24 (random features regression). The block matrix printed there has
  `Zᵀ` in the lower left corner; its Schur complement is `1 - Z Zᵀ`, and `-Zᵀ` gives the stated
  trace with `(1 + Z Zᵀ)⁻¹`.
* S. Mei and A. Montanari, *The generalization error of random features regression*, Comm. Pure
  Appl. Math. 75 (2022).
-/

public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **The mixed derivative of the log determinant** of an affine pencil at an invertible matrix:
`∂_t ∂_s log det (A + s P + t Q) = - tr (A⁻¹ Q A⁻¹ P)` at `s = t = 0`. -/
theorem hasDerivAt_deriv_log_det_add_smul_add_smul (A P Q : Matrix n n ℝ) (hA : IsUnit A.det) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => Real.log (A + s • P + t • Q).det) 0)
      (-(A⁻¹ * Q * A⁻¹ * P).trace) 0 := by
  have hline (B C : Matrix n n ℝ) : HasDerivAt (fun s : ℝ => B + s • C) C 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const C).const_add B
  have hdet : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (A + t • Q).det := by
    have hc : Continuous fun t : ℝ => (A + t • Q).det := by fun_prop
    have h0 : (A + (0 : ℝ) • Q).det ≠ 0 := by simpa using hA.ne_zero
    exact (hc.continuousAt.eventually_ne h0).mono fun t ht => isUnit_iff_ne_zero.2 ht
  have hs : (fun t : ℝ => ((A + t • Q)⁻¹ * P).trace) =ᶠ[𝓝 0]
      fun t : ℝ => deriv (fun s : ℝ => Real.log (A + s • P + t • Q).det) 0 := by
    filter_upwards [hdet] with t ht
    have hu : IsUnit (A + t • Q + (0 : ℝ) • P).det := by simpa using ht
    have h := ((hline (A + t • Q) P).matrix_det hu).log hu.ne_zero
    rw [mul_div_cancel_left₀ _ hu.ne_zero, zero_smul, add_zero] at h
    simp only [add_right_comm A _ (t • Q)]
    exact h.deriv.symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ hs.symm
  have hu : IsUnit A := (isUnit_iff_isUnit_det A).2 hA
  have hinv : HasDerivAt (fun t : ℝ => (A + t • Q)⁻¹) (-(A⁻¹ * Q * A⁻¹)) 0 := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit)
    have h2 := h.comp_hasDerivAt_of_eq 0 (hline A Q) (by simp)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · exact nonsing_inv_eq_ringInverse _
    · simp [ContinuousLinearMap.mulLeftRight_apply, coe_units_inv]
  have htr := (LinearMap.toContinuousLinearMap
    (traceLinearMap n ℝ ℝ ∘ₗ LinearMap.mulRight ℝ P)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinv
  refine htr.congr_deriv ?_
  simp [trace_neg]

/-- **The linear pencil of the random features model**: the trace
`tr (H (1 + Z Zᵀ)⁻¹ Z Q Zᵀ (1 + Z Zᵀ)⁻¹)` is the mixed derivative of the log determinant of
`[[1 + s H, Z], [-Zᵀ, 1 + t Q]]` at `s = t = 0`. -/
theorem hasDerivAt_deriv_log_det_fromBlocks (H : Matrix n n ℝ) (Z : Matrix n m ℝ)
    (Q : Matrix m m ℝ) :
    HasDerivAt
      (fun t : ℝ => deriv (fun s : ℝ =>
        Real.log (fromBlocks (1 + s • H) Z (-Zᵀ) (1 + t • Q)).det) 0)
      (H * (1 + Z * Zᵀ)⁻¹ * Z * Q * Zᵀ * (1 + Z * Zᵀ)⁻¹).trace 0 := by
  set S := (1 + Z * Zᵀ)⁻¹ with hS
  have hpd : (1 + Z * Zᵀ).PosDef := by
    refine PosDef.one.add_posSemidef ?_
    simpa using posSemidef_self_mul_conjTranspose Z
  have hSu : IsUnit (1 + Z * Zᵀ).det := (isUnit_iff_isUnit_det _).1 hpd.isUnit
  set A := fromBlocks (1 : Matrix n n ℝ) Z (-Zᵀ) 1 with hA
  have hdet : IsUnit A.det := by
    rw [hA, det_fromBlocks_one₂₂, Matrix.mul_neg, sub_neg_eq_add]
    exact hSu
  have hAinv : A⁻¹ = fromBlocks S (-(S * Z)) (Zᵀ * S) (1 - Zᵀ * S * Z) := by
    refine inv_eq_right_inv ?_
    have h1 : S + Z * (Zᵀ * S) = 1 := by
      rw [← Matrix.mul_assoc]
      nth_rewrite 1 [← Matrix.one_mul S]
      rw [← Matrix.add_mul, hS, mul_nonsing_inv _ hSu]
    have h2 : -(S * Z) + Z * (1 - Zᵀ * S * Z) = 0 := by
      have h := congrArg (· * Z) h1
      simp only [Matrix.add_mul, Matrix.one_mul] at h
      rw [Matrix.mul_sub, Matrix.mul_one]
      simp only [← Matrix.mul_assoc] at h ⊢
      nth_rewrite 2 [← h]
      abel
    rw [hA, fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · rw [Matrix.one_mul, h1]
    · rw [Matrix.one_mul, h2]
    · simp
    · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_assoc]
      abel
  have h := hasDerivAt_deriv_log_det_add_smul_add_smul A (fromBlocks H 0 0 0)
    (fromBlocks 0 0 0 Q) hdet
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun s => ?_)
    simp [hA, fromBlocks_smul, fromBlocks_add]
  rw [hAinv]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    trace, diag, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Finset.sum_const_zero]
  change -(-(S * Z) * Q * (Zᵀ * S) * H).trace = (H * S * Z * Q * Zᵀ * S).trace
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, trace_neg, neg_neg,
    trace_mul_comm _ H]
  simp only [Matrix.mul_assoc]

end Matrix
