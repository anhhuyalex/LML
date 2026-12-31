/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalDiagonalization
import Mathlib.Algebra.Order.Star.Real

/-!
# Traces against a matrix with few large eigenvalues

Let `A = U diag(l) Uᵀ` with `U` orthogonal and `|l i| ≤ 1`, and let `V` be a positive semidefinite
matrix with `V ≤ Λ + E` for a number `Λ` and a positive semidefinite matrix `E`. Then the trace of
`A V` is at most `tr E + ∑ i, |l i| * w i`, with weights `w i` between `0` and `Λ` whose sum is at
most `tr V`. So the trace is small compared with `tr V` if only few eigenvalues of `A` are not
small.

## Main results

* `Matrix.exists_abs_trace_mul_le_of_diagonalization`: the bound for the trace of `A V`.
* `Matrix.exists_abs_trace_mul_mul_le_of_diagonalization`: the same bound for the trace of `A Q V`,
  where `Q` is an orthogonal projection that commutes with `A`.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, arXiv:2612.39737], the spectral step in the comparison of
  the Edwards–Anderson model with the Sherrington–Kirkpatrick model.
-/

public section

open scoped Matrix

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A V E Q : Matrix n n ℝ} {U : Matrix n m ℝ} {l : m → ℝ} {Λ : ℝ}

/-- **The trace against a matrix with few large eigenvalues.** Let `A = U diag(l) Uᵀ` with `U`
orthogonal and `|l i| ≤ 1`, let `V` and `E` be positive semidefinite, `Λ ≥ 0` and `V ≤ Λ + E`. Then
`|tr (A V)| ≤ tr E + ∑ i, |l i| * w i` for some weights `0 ≤ w i ≤ Λ` with `∑ i, w i ≤ tr V`. -/
theorem exists_abs_trace_mul_le_of_diagonalization (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : A = U * diagonal l * Uᵀ) (hl : ∀ i, |l i| ≤ 1) (hV : V.PosSemidef) (hE : E.PosSemidef)
    (hΛ : 0 ≤ Λ) (h : (Λ • (1 : Matrix n n ℝ) + E - V).PosSemidef) :
    ∃ w : m → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ Λ) ∧ ∑ i, w i ≤ V.trace ∧
      |(A * V).trace| ≤ E.trace + ∑ i, |l i| * w i := by
  have hd {M : Matrix n n ℝ} (hM : M.PosSemidef) (i : m) : 0 ≤ (Uᵀ * M * U) i i := by
    simpa using (hM.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  have ht (M : Matrix n n ℝ) : ∑ i, (Uᵀ * M * U) i i = M.trace := by
    have h2 : (Uᵀ * M * U).trace = M.trace := by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    exact h2
  have h1 (i : m) : (Uᵀ * V * U) i i ≤ Λ + (Uᵀ * E * U) i i := by
    have h2 := hd h i
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hU'] at h2
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h2
    linarith
  refine ⟨fun i => min ((Uᵀ * V * U) i i) Λ, fun i => ⟨le_min (hd hV i) hΛ, min_le_right _ _⟩,
    (Finset.sum_le_sum fun i _ => min_le_left _ _).trans_eq (ht V), ?_⟩
  rw [trace_mul_eq_of_diagonalization hA, ← ht E, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hd hV i)]
  have h4 := h1 i
  have h5 := hd hE i
  have h6 := hl i
  have h7 := abs_nonneg (l i)
  have h8 : (Uᵀ * V * U) i i ≤ (Uᵀ * E * U) i i + min ((Uᵀ * V * U) i i) Λ := by
    rcases min_choice ((Uᵀ * V * U) i i) Λ with h | h <;> rw [h] <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left h8 h7, mul_le_mul_of_nonneg_right h6 h5]

/-- The bound of `Matrix.exists_abs_trace_mul_le_of_diagonalization` for the trace of `A Q V`, where
`Q` is an orthogonal projection (`Q` is Hermitian and `Q * Q = Q`) that commutes with `A`. -/
theorem exists_abs_trace_mul_mul_le_of_diagonalization (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : A = U * diagonal l * Uᵀ) (hl : ∀ i, |l i| ≤ 1) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hAQ : A * Q = Q * A) (hV : V.PosSemidef) (hE : E.PosSemidef) (hΛ : 0 ≤ Λ)
    (h : (Λ • (1 : Matrix n n ℝ) + E - V).PosSemidef) :
    ∃ w : m → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ Λ) ∧ ∑ i, w i ≤ V.trace ∧
      |(A * Q * V).trace| ≤ E.trace + ∑ i, |l i| * w i := by
  have hQt : Qᴴ = Q := hQ
  have hP : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQt]
  have hPP : (1 - Q) * (1 - Q) = 1 - Q := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hQQ]
  have hc {M : Matrix n n ℝ} (hM : M.PosSemidef) : (Q * M * Q).PosSemidef := by
    have h1 := hM.conjTranspose_mul_mul_same Q
    rwa [hQt] at h1
  have ht {M : Matrix n n ℝ} (hM : M.PosSemidef) : (Q * M * Q).trace ≤ M.trace := by
    have h1 : ((1 - Q) * M * (1 - Q)).PosSemidef := by
      have h2 := hM.conjTranspose_mul_mul_same (1 - Q)
      rwa [hP] at h2
    have h2 : ((1 - Q) * M * (1 - Q)).trace = M.trace - (Q * M).trace := by
      rw [Matrix.trace_mul_cycle, hPP]
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul]
    have h3 : (Q * M * Q).trace = (Q * M).trace := by rw [Matrix.trace_mul_cycle, hQQ]
    linarith [h1.trace_nonneg]
  have h1 : (Λ • (1 : Matrix n n ℝ) + Q * E * Q - Q * V * Q).PosSemidef := by
    have h2 : (1 - Q).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
      rwa [hP, hPP] at this
    convert (hc h).add (h2.smul hΛ) using 1
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hQQ, smul_sub]
    abel
  obtain ⟨w, hw, hs, ha⟩ := exists_abs_trace_mul_le_of_diagonalization hU hU' hA hl (hc hV) (hc hE)
    hΛ h1
  refine ⟨w, hw, hs.trans (ht hV), ?_⟩
  have h3 : (A * (Q * V * Q)).trace = (A * Q * V).trace := by
    have h4 : Q * (A * Q) = A * Q := by rw [← Matrix.mul_assoc, ← hAQ, Matrix.mul_assoc, hQQ]
    calc (A * (Q * V * Q)).trace = (A * Q * V * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (A * Q) * V).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4]
  rw [h3] at ha
  linarith [ht hE]

end Matrix
