/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.Normed

/-!
# Derivatives of the ridge resolvent

The derivative of `(M + t)⁻¹` in `t > 0` for a real positive semidefinite matrix `M`, and of the
traces `tr (B (M + t)⁻ᵏ)`.

## Main results

* `Matrix.PosSemidef.hasDerivAt_inv_add_smul_one`
* `Matrix.PosSemidef.hasDerivAt_trace_mul_inv_pow`
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ} {t : ℝ}

/-- The derivative of the resolvent `(M + t)⁻¹` in `t` is `-(M + t)⁻²`. -/
theorem PosSemidef.hasDerivAt_inv_add_smul_one (hM : M.PosSemidef) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (M + t • (1 : Matrix d d ℝ))⁻¹)
      (-((M + t • 1)⁻¹ * (M + t • 1)⁻¹)) t := by
  obtain ⟨u, hu⟩ := hM.isUnit_add_smul_one ht
  have h1 : HasDerivAt (fun t : ℝ => M + t • (1 : Matrix d d ℝ)) 1 t := by
    have h := ((hasDerivAt_id' t).smul_const (1 : Matrix d d ℝ)).const_add M
    rwa [one_smul] at h
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h2
  have h3 := h2.comp_hasDerivAt t h1
  have hinv : (↑u⁻¹ : Matrix d d ℝ) = (M + t • 1)⁻¹ := by
    rw [nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simpa only [Function.comp_def, ← nonsing_inv_eq_ringInverse, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_one, hinv] using h3

/-- The derivative in `t` of `tr (B (M + t)⁻ᵏ)`. -/
theorem PosSemidef.hasDerivAt_trace_mul_inv_pow (hM : M.PosSemidef) (ht : 0 < t)
    (B : Matrix d d ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ => (B * (M + t • (1 : Matrix d d ℝ))⁻¹ ^ k).trace)
      (-k * (B * (M + t • 1)⁻¹ ^ (k + 1)).trace) t := by
  have h := (hM.hasDerivAt_inv_add_smul_one ht).fun_pow' k
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((traceLinearMap d ℝ ℝ).comp (LinearMap.mulLeft ℝ B))
  have h' := L.hasFDerivAt.comp_hasDerivAt t h
  refine h'.congr_deriv ?_
  set G := (M + t • (1 : Matrix d d ℝ))⁻¹
  have hsum : ∑ i ∈ Finset.range k, G ^ (k.pred - i) * -(G * G) * G ^ i =
      -(k • G ^ (k + 1)) := by
    have e (i : ℕ) (hi : i ∈ Finset.range k) :
        G ^ (k.pred - i) * -(G * G) * G ^ i = -G ^ (k + 1) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← sq, ← pow_add, ← pow_add]
      congr 2
      have := Finset.mem_range.1 hi
      simp only [Nat.pred_eq_sub_one]
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, smul_neg]
  rw [hsum, map_neg]
  change -(B * (k • G ^ (k + 1))).trace = -k * (B * G ^ (k + 1)).trace
  rw [Matrix.mul_smul, trace_smul, nsmul_eq_mul, neg_mul]

end Matrix
