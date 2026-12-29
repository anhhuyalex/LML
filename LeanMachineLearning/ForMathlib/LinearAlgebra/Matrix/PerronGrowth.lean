/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The growth of the matrix elements of a positive matrix

For a matrix with positive entries, the matrix elements `x ⬝ᵥ A ^ m *ᵥ x` between positive vectors
grow like the powers of the Perron eigenvalue. So the limit of `(1/m) log (x ⬝ᵥ A ^ m *ᵥ x)`
is the logarithm of that eigenvalue: an exact free energy gives the largest eigenvalue of a
transfer matrix, without computing any eigenvector.

## Main results

* `Matrix.exists_pos_mulVec_eq_smul_tendsto_log`: the statement above.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 1981, Chapter 1.
-/

public section

open Finset Filter
open scoped Topology

namespace Matrix

variable {n : Type*} [Fintype n]

/-- A matrix element of a nonnegative matrix is monotone in both vectors. -/
private lemma dotProduct_mulVec_mono {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {x y : n → ℝ} {K : ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ K * y i) :
    x ⬝ᵥ (B *ᵥ x) ≤ K ^ 2 * (y ⬝ᵥ (B *ᵥ y)) := by
  have h : K ^ 2 * (y ⬝ᵥ (B *ᵥ y)) = (K • y) ⬝ᵥ (B *ᵥ (K • y)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hle (i : n) : x i ≤ (K • y) i := hxy i
  rw [h]
  refine sum_le_sum fun i _ ↦ mul_le_mul (hle i) ?_ ?_ ((hx i).trans (hle i))
  · exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hB i j)
  · exact sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hx j)

/-- A sequence between positive multiples of `r ^ m` has logarithmic growth rate `log r`. -/
private lemma tendsto_log_div_of_mul_pow_le {f : ℕ → ℝ} {r c C : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hlow : ∀ m, c * r ^ m ≤ f m) (hup : ∀ m, f m ≤ C * r ^ m) :
    Tendsto (fun m : ℕ ↦ Real.log (f m) / (m + 1)) atTop (𝓝 (Real.log r)) := by
  have hC : 0 < C := by
    have := (hlow 0).trans (hup 0)
    rw [pow_zero, mul_one, mul_one] at this
    exact hc.trans_le this
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim (a : ℝ) : Tendsto (fun m : ℕ ↦ a * (1 / ((m : ℝ) + 1)) +
      (1 - 1 / ((m : ℝ) + 1)) * Real.log r) atTop (𝓝 (Real.log r)) := by
    simpa using (h1.const_mul a).add ((h1.const_sub 1).mul_const (Real.log r))
  have heq (a : ℝ) (m : ℕ) : a * (1 / ((m : ℝ) + 1)) + (1 - 1 / ((m : ℝ) + 1)) * Real.log r =
      (a + m * Real.log r) / (m + 1) := by
    have : (m : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    field_simp
    ring
  have hlog (a : ℝ) (ha : 0 < a) (m : ℕ) :
      Real.log (a * r ^ m) = Real.log a + m * Real.log r := by
    rw [Real.log_mul ha.ne' (pow_pos hr m).ne', Real.log_pow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim (Real.log c)) (hlim (Real.log C))
    (fun m ↦ ?_) fun m ↦ ?_
  · rw [heq, ← hlog c hc]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos hc (pow_pos hr m)) (hlow m)) (by positivity)
  · rw [heq, ← hlog C hC]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log ((mul_pos hc (pow_pos hr m)).trans_le (hlow m)) (hup m)) (by positivity)

/-- **The Perron eigenvalue from the growth of a matrix element.** A matrix with positive entries
has a positive eigenvalue `r` with a positive eigenvector such that
`log (x ⬝ᵥ A ^ m *ᵥ x) / (m + 1) → log r` for every positive vector `x`. -/
theorem exists_pos_mulVec_eq_smul_tendsto_log [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ A *ᵥ u = r • u ∧
      ∀ x : n → ℝ, (∀ i, 0 < x i) →
        Tendsto (fun m : ℕ ↦ Real.log (x ⬝ᵥ (A ^ m *ᵥ x)) / (m + 1)) atTop (𝓝 (Real.log r)) := by
  obtain ⟨r, hr, u, hu, hAu⟩ := exists_mulVec_eq_smul_of_pos hA
  refine ⟨r, hr, u, hu, hAu, fun x hx ↦ ?_⟩
  have hpow (m : ℕ) : A ^ m *ᵥ u = r ^ m • u := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, hAu, mulVec_smul, ih, smul_smul, pow_succ']
  have hAm (m : ℕ) (i j : n) : 0 ≤ (A ^ m) i j := by
    induction m generalizing i j with
    | zero =>
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hA k j).le
  set K : ℝ := ∑ i, (x i / u i + u i / x i) with hK
  have hterm (i : n) : x i / u i + u i / x i ≤ K :=
    single_le_sum (f := fun i ↦ x i / u i + u i / x i)
      (fun j _ ↦ (add_pos (div_pos (hx j) (hu j)) (div_pos (hu j) (hx j))).le) (mem_univ i)
  have hxu (i : n) : x i ≤ K * u i :=
    (div_le_iff₀ (hu i)).1 ((le_add_of_nonneg_right (div_pos (hu i) (hx i)).le).trans (hterm i))
  have hux (i : n) : u i ≤ K * x i :=
    (div_le_iff₀ (hx i)).1 ((le_add_of_nonneg_left (div_pos (hx i) (hu i)).le).trans (hterm i))
  set N : ℝ := u ⬝ᵥ u with hN
  have hN0 : 0 < N := sum_pos (fun i _ ↦ mul_pos (hu i) (hu i)) univ_nonempty
  have hK0 : 0 < K := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact (add_pos (div_pos (hx i) (hu i)) (div_pos (hu i) (hx i))).trans_le (hterm i)
  have huu (m : ℕ) : u ⬝ᵥ (A ^ m *ᵥ u) = N * r ^ m := by
    rw [hpow, dotProduct_smul, smul_eq_mul, mul_comm]
  refine tendsto_log_div_of_mul_pow_le (c := N / K ^ 2) (C := K ^ 2 * N) hr
    (div_pos hN0 (pow_pos hK0 2)) (fun m ↦ ?_) fun m ↦ ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀' (pow_pos hK0 2), ← huu]
    exact dotProduct_mulVec_mono (hAm m) (fun i ↦ (hu i).le) hux
  · rw [mul_assoc, ← huu]
    exact dotProduct_mulVec_mono (hAm m) (fun i ↦ (hx i).le) hxu

end Matrix
