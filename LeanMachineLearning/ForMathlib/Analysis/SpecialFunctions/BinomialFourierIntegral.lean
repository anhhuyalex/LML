/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Binomial coefficients as Fourier integrals

The "Dirac--Fourier" step of Krzakala--Zdeborová, Section 1.5, replaces the constraint
`∑ᵢ Sᵢ = N m` by an integral over a conjugate variable. For spins in `{-1, 1}` the constraint is
an integer constraint, and the delta function becomes the orthogonality of the characters
`θ ↦ exp (i k θ)` on `[-π, π]`:

* `integral_exp_intCast_mul_I_neg_pi_pi`: `∫_{-π}^{π} exp (i k θ) dθ = 2π` if `k = 0`, else `0`;
* `choose_mul_two_pi_eq_integral_cos_pow_mul_cos`:
  `C(N, j) · 2π = ∫_{-π}^{π} (2 cos θ)^N cos ((2j - N) θ) dθ`, since
  `∑_S exp (i θ ∑ Sᵢ) = (2 cos θ)^N` and `C(N, j)` configurations have `2j - N` as the sum of the
  spins.
-/

@[expose] public section

open Complex Real intervalIntegral

/-- **Orthogonality of characters on `[-π, π]`**: `∫_{-π}^{π} exp (i k θ) dθ` is `2π` for `k = 0`
and `0` for every other integer `k`. -/
theorem integral_exp_intCast_mul_I_neg_pi_pi (k : ℤ) :
    ∫ θ : ℝ in -π..π, Complex.exp (k * θ * I) = if k = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
    ring
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) I_ne_zero
    simp_rw [show ∀ θ : ℝ, (k : ℂ) * θ * I = (k * I) * θ from fun θ => by ring]
    rw [integral_exp_mul_complex hc]
    have h : Complex.exp (k * I * (π : ℂ)) = Complex.exp (k * I * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [h, sub_self, zero_div]

/-- **A binomial coefficient is a Fourier coefficient of `(2 cos θ)^N`**:
`C(N, j) · 2π = ∫_{-π}^{π} (2 cos θ)^N exp (-i (2j - N) θ) dθ`. -/
theorem choose_mul_two_pi_eq_integral_cos_pow (N j : ℕ) :
    (N.choose j : ℂ) * (2 * π) =
      ∫ θ : ℝ in -π..π, (2 * Complex.cos θ) ^ N * Complex.exp (-((2 * j - N : ℤ) : ℂ) * θ * I) := by
  have hterm : ∀ θ : ℝ,
      (2 * Complex.cos θ) ^ N * Complex.exp (-((2 * j - N : ℤ) : ℂ) * θ * I) =
        ∑ l ∈ Finset.range (N + 1),
          (N.choose l : ℂ) * Complex.exp (((2 * l - 2 * j : ℤ) : ℂ) * θ * I) := by
    intro θ
    rw [Complex.two_cos, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    have key : Complex.exp (l * (θ * I)) * Complex.exp (↑(N - l) * (-θ * I)) *
        Complex.exp (-((2 * j - N : ℤ) : ℂ) * θ * I) =
          Complex.exp (((2 * l - 2 * j : ℤ) : ℂ) * θ * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast [Nat.cast_sub hl']
      ring
    linear_combination (N.choose l : ℂ) * key
  have hint : ∀ l ∈ Finset.range (N + 1), IntervalIntegrable
      (fun θ : ℝ => (N.choose l : ℂ) * Complex.exp (((2 * l - 2 * j : ℤ) : ℂ) * θ * I))
      MeasureTheory.volume (-π) π := fun l _ =>
    (by fun_prop : Continuous fun θ : ℝ =>
      (N.choose l : ℂ) * Complex.exp (((2 * l - 2 * j : ℤ) : ℂ) * θ * I)).intervalIntegrable _ _
  rw [integral_congr fun θ _ => hterm θ, intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_intCast_mul_I_neg_pi_pi]
  have hiff : ∀ l : ℕ, (2 * (l : ℤ) - 2 * j = 0) ↔ l = j := fun l => by omega
  simp_rw [hiff, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (N + 1)) j]
  by_cases hj : j ∈ Finset.range (N + 1)
  · simp only [hj, ite_true]
  · rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hj), Nat.cast_zero, zero_mul]
    simp [hj]

/-- **The real form**: `C(N, j) · 2π = ∫_{-π}^{π} (2 cos θ)^N cos ((2j - N) θ) dθ`. -/
theorem choose_mul_two_pi_eq_integral_cos_pow_mul_cos (N j : ℕ) :
    (N.choose j : ℝ) * (2 * π) =
      ∫ θ : ℝ in -π..π, (2 * Real.cos θ) ^ N * Real.cos (((2 * j - N : ℤ) : ℝ) * θ) := by
  have h := congrArg Complex.re (choose_mul_two_pi_eq_integral_cos_pow N j)
  have hre : ∀ θ : ℝ, ((2 * Complex.cos θ) ^ N *
      Complex.exp (-((2 * j - N : ℤ) : ℂ) * θ * I)).re =
        (2 * Real.cos θ) ^ N * Real.cos (((2 * j - N : ℤ) : ℝ) * θ) := fun θ => by
    have e1 : (2 * Complex.cos θ) ^ N = (((2 * Real.cos θ) ^ N : ℝ) : ℂ) := by push_cast; rfl
    have e2 : -((2 * j - N : ℤ) : ℂ) * θ * I = (((-(((2 * j - N : ℤ) : ℝ) * θ)) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e1, e2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hI : IntervalIntegrable (fun θ : ℝ => (2 * Complex.cos θ) ^ N *
      Complex.exp (-((2 * j - N : ℤ) : ℂ) * θ * I)) MeasureTheory.volume (-π) π :=
    (by fun_prop : Continuous fun θ : ℝ => (2 * Complex.cos θ) ^ N *
      Complex.exp (-((2 * j - N : ℤ) : ℂ) * θ * I)).intervalIntegrable _ _
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hI
  simp only [Complex.reCLM_apply] at hcomm
  have hlhs : ((N.choose j : ℂ) * (2 * π)) = (((N.choose j : ℝ) * (2 * π) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hlhs, Complex.ofReal_re] at h
  rw [h, ← hcomm]
  exact integral_congr fun θ _ => hre θ
