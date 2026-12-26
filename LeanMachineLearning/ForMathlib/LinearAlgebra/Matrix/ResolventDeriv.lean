/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Derivatives of the ridge resolvent

The derivative in `t > 0` of the traces `tr (B (M + t)⁻ᵏ)` for a real positive semidefinite matrix
`M`. The derivative of the resolvent itself is Mathlib's
`hasDerivAt_resolvent_const_left`.

## Main results

* `Matrix.PosSemidef.hasDerivAt_trace_mul_inv_pow`
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ} {t : ℝ}

/-- The derivative in `t` of `tr (B (M + t)⁻ᵏ)`. -/
theorem PosSemidef.hasDerivAt_trace_mul_inv_pow (hM : M.PosSemidef) (ht : 0 < t)
    (B : Matrix d d ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ => (B * (M + t • (1 : Matrix d d ℝ))⁻¹ ^ k).trace)
      (-k * (B * (M + t • 1)⁻¹ ^ (k + 1)).trace) t := by
  have he : (fun t : ℝ => (M + t • (1 : Matrix d d ℝ))⁻¹) = resolvent (-M) := by
    funext t
    simp only [resolvent, sub_neg_eq_add, add_comm M, Algebra.algebraMap_eq_smul_one,
      nonsing_inv_eq_ringInverse]
  have hmem : t ∈ resolventSet ℝ (-M) := by
    rw [spectrum.mem_resolventSet_iff, sub_neg_eq_add, add_comm, Algebra.algebraMap_eq_smul_one]
    exact (hM.posDef_add_smul_one ht).isUnit
  have h1 : HasDerivAt (fun t : ℝ => (M + t • (1 : Matrix d d ℝ))⁻¹)
      (-((M + t • 1)⁻¹ * (M + t • 1)⁻¹)) t := by
    rw [← sq, show (M + t • (1 : Matrix d d ℝ))⁻¹ = resolvent (-M) t from congrFun he t, he]
    exact hasDerivAt_resolvent_const_left hmem
  have h := h1.fun_pow' k
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((traceLinearMap d ℝ ℝ).comp (LinearMap.mulLeft ℝ B))
  have hL (x : Matrix d d ℝ) : L x = (B * x).trace := rfl
  have h' := L.hasFDerivAt.comp_hasDerivAt t h
  refine h'.congr_deriv ?_
  set G := (M + t • (1 : Matrix d d ℝ))⁻¹
  have hsum : ∑ i ∈ Finset.range k, G ^ (k.pred - i) * -(G * G) * G ^ i =
      -(k • G ^ (k + 1)) := by
    have e (i : ℕ) (hi : i ∈ Finset.range k) :
        G ^ (k.pred - i) * -(G * G) * G ^ i = -G ^ (k + 1) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, ← sq, ← pow_add]
      congr 2
      have := Finset.mem_range.1 hi
      simp only [Nat.pred_eq_sub_one]
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, smul_neg]
  have hk : (B * k • G ^ (k + 1)).trace = k * (B * G ^ (k + 1)).trace := by
    rw [Matrix.mul_smul, trace_smul, nsmul_eq_mul]
  rw [hsum, map_neg, hL, hk]
  exact (neg_mul _ _).symm

end Matrix
