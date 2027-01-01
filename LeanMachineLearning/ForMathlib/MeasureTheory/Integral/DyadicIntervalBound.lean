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
* `exists_forall_lintegral_sqrt_Icc_le`: if the integrals of `f ≥ 0` over finitely many dyadic
  intervals are small, then so is the integral of `√f` over `[s, T]`.

## References

No particular source: this is the usual summation over dyadic scales.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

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

/-- If the integral of `f ≥ 0` over `[s, 2 s]` is at most `η ^ 2 / s`, then the integral of `√f` is
at most `η`. -/
private theorem lintegral_sqrt_le_of_intervalIntegral_le {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (h0 : ∀ t, 0 ≤ f t) {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η)
    (h : ∫ t in s..2 * s, f t ≤ η / s * η) :
    ∫⁻ t in Icc s (2 * s), ENNReal.ofReal (√(f t)) ≤ ENNReal.ofReal η := by
  have hγ : 0 < η / s := by positivity
  have hle (t : ℝ) : √(f t) ≤ (η / s + f t / (η / s)) / 2 := by
    have h1 := Real.sq_sqrt (h0 t)
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have h2 : η / s + f t / (η / s) - √(f t) * 2 = (η / s - √(f t)) ^ 2 / (η / s) := by
      rw [sub_sq, h1]
      field_simp
      ring
    rw [h2]
    positivity
  have hint : IntervalIntegrable (fun t => (η / s + f t / (η / s)) / 2)
      volume s (2 * s) := ((by simp : IntervalIntegrable (fun _ => η / s) volume s (2 * s)).add
        ((hf _ _).div_const _)).div_const _
  refine (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hle t)).trans ?_
  rw [← restrict_Ioc_eq_restrict_Icc, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hint)
    (.of_forall fun t => (Real.sqrt_nonneg _).trans (hle t)),
    ← intervalIntegral.integral_of_le (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := intervalIntegral.integral_div (a := s) (b := 2 * s) (μ := volume) (η / s) f
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by simp) ((hf _ _).div_const _), intervalIntegral.integral_const, h6]
  have h4 : (∫ t in s..2 * s, f t) / (η / s) ≤ η := (div_le_iff₀ hγ).2 (h.trans_eq (mul_comm _ _))
  have h5 : (2 * s - s) • (η / s) = η := by rw [smul_eq_mul]; field_simp; ring
  linarith

/-- The integral over `[s, 2 ^ m * s]` is at most the sum of the integrals over the intervals
`[2 ^ k * s, 2 ^ (k + 1) * s]`. -/
private theorem setLIntegral_Icc_two_pow_le (f : ℝ → ℝ≥0∞) (s : ℝ) (m : ℕ) :
    ∫⁻ t in Ioc s (2 ^ m * s), f t ≤
      ∑ k ∈ Finset.range m, ∫⁻ t in Icc (2 ^ k * s) (2 * (2 ^ k * s)), f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (lintegral_mono_set (t := Ioc s (2 ^ m * s) ∪ Icc (2 ^ m * s) (2 * (2 ^ m * s)))
      fun t ht => ?_).trans ((lintegral_union_le _ _ _).trans (add_le_add_left ih _))
    rcases le_total t (2 ^ m * s) with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2.trans_eq (by ring)⟩

/-- **Integral of a square root over `[s, T]` from the dyadic intervals.** For `0 < s` and `η > 0`
there are a number `m` and an `ε > 0` such that the integral of `√f` over `[s, T]` is at most `η`
for every locally integrable `f ≥ 0` whose integrals over the intervals
`[2 ^ k * s, 2 ^ (k + 1) * s]`, `k < m`, are at most `ε`. -/
theorem exists_forall_lintegral_sqrt_Icc_le {s η : ℝ} (hs : 0 < s) (T : ℝ) (hη : 0 < η) :
    ∃ m : ℕ, ∃ ε > 0, ∀ f : ℝ → ℝ, (∀ a b, IntervalIntegrable f volume a b) → (∀ t, 0 ≤ f t) →
      (∀ k < m, ∫ t in 2 ^ k * s..2 * (2 ^ k * s), f t ≤ ε) →
      ∫⁻ t in Icc s T, ENNReal.ofReal (√(f t)) ≤ ENNReal.ofReal η := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / s) one_lt_two
  have hη' : 0 < η / (m + 1) := by positivity
  refine ⟨m, η / (m + 1) / (2 ^ m * s) * (η / (m + 1)), by positivity, fun f hf h0 h => ?_⟩
  rw [← restrict_Ioc_eq_restrict_Icc]
  refine (lintegral_mono_set (Ioc_subset_Ioc_right ((div_lt_iff₀ hs).1 hm).le)).trans
    ((setLIntegral_Icc_two_pow_le _ s m).trans ((Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (η / (m + 1))) fun k hk => ?_).trans ?_))
  · have hk' := Finset.mem_range.1 hk
    have hle : (2 : ℝ) ^ k * s ≤ 2 ^ m * s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk'.le) hs.le
    exact lintegral_sqrt_le_of_intervalIntegral_le hf h0 (by positivity) hη' ((h k hk').trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hη'.le (by positivity) hle) hη'.le))
  · rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
