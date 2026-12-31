/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals over dyadic intervals

An estimate for `∫ x in s..2 * s, f x` that grows like a power of `s` gives an estimate of the same
order for `∫ x in 0..T, f x`: halve `T` until it is of order one, and sum a geometric series.

## Main results

* `intervalIntegral_le_add_rpow_of_dyadic`: the estimate, with the constant `(2 ^ r - 1)⁻¹` of the
  geometric series.

## References

No particular source: this is the usual summation over dyadic scales.
-/

public section

open MeasureTheory

/-- **Summation over dyadic scales.** Let `∫ x in s..2 * s, f x ≤ A s ^ r` for every `s ≥ s₀`, where
`r > 0`, and let `∫ x in 0..T, f x ≤ B` for `T ≤ 2 s₀`. Then
`∫ x in 0..T, f x ≤ B + A / (2 ^ r - 1) * T ^ r` for every `T ≥ 0`. -/
theorem intervalIntegral_le_add_rpow_of_dyadic {f : ℝ → ℝ} {A B r s₀ : ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hA : 0 ≤ A) (hr : 0 < r) (hs₀ : 0 < s₀)
    (hB : ∀ T ∈ Set.Icc 0 (2 * s₀), ∫ x in (0 : ℝ)..T, f x ≤ B)
    (h : ∀ s ≥ s₀, ∫ x in s..2 * s, f x ≤ A * s ^ r) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in (0 : ℝ)..T, f x ≤ B + A / (2 ^ r - 1) * T ^ r := by
  have h2 : (0 : ℝ) < 2 ^ r - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two hr)
  have key (n : ℕ) : ∀ T ∈ Set.Icc 0 (2 ^ n * (2 * s₀)),
      ∫ x in (0 : ℝ)..T, f x ≤ B + A / (2 ^ r - 1) * T ^ r := by
    induction n with
    | zero =>
      intro T hT
      rw [pow_zero, one_mul] at hT
      have := Real.rpow_nonneg hT.1 r
      exact (hB T hT).trans (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      intro T hT
      rcases le_total T (2 * s₀) with hTs | hTs
      · have := Real.rpow_nonneg hT.1 r
        exact (hB T ⟨hT.1, hTs⟩).trans (le_add_of_nonneg_right (by positivity))
      have h1 := ih (T / 2) ⟨by linarith [hT.1], by
        have := hT.2
        rw [pow_succ] at this
        linarith⟩
      have h3 := h (T / 2) (by linarith)
      rw [mul_div_cancel₀ T two_ne_zero] at h3
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 (T / 2)) (hf (T / 2) T)]
      refine (add_le_add h1 h3).trans_eq ?_
      have h4 : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos two_pos r).ne'
      rw [Real.div_rpow hT.1 zero_le_two]
      field_simp
      ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (2 * s₀)) (one_lt_two (α := ℝ))
  exact key n T ⟨hT, ((div_lt_iff₀ (by positivity)).1 hn).le⟩
