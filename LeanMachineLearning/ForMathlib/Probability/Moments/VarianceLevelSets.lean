/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance

/-!
# A lower bound for the variance from two level sets

If `X ≤ a` has probability `p` and `X ≥ b` has probability `q`, where `a < b`, then the variance of
`X` is at least `p q (b - a)² / (p + q)`. There is equality for a variable with the two values `a`
and `b`.

## Main results

* `ProbabilityTheory.measureReal_mul_measureReal_mul_sq_sub_le`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The variance is large if two distant level sets are large**:
`μ {X ≤ a} μ {b ≤ X} (b - a)² ≤ (μ {X ≤ a} + μ {b ≤ X}) Var[X]` for `a < b`. -/
theorem measureReal_mul_measureReal_mul_sq_sub_le [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) {a b : ℝ} (hab : a < b) :
    μ.real {ω | X ω ≤ a} * μ.real {ω | b ≤ X ω} * (b - a) ^ 2 ≤
      (μ.real {ω | X ω ≤ a} + μ.real {ω | b ≤ X ω}) * Var[X; μ] := by
  have hm := hX.aestronglyMeasurable.aemeasurable
  have hA : NullMeasurableSet {ω | X ω ≤ a} μ := nullMeasurableSet_le hm aemeasurable_const
  have hB : NullMeasurableSet {ω | b ≤ X ω} μ := nullMeasurableSet_le aemeasurable_const hm
  rw [variance_eq_integral hm]
  set m := ∫ ω, X ω ∂μ
  set s := max (m - a) 0
  set t := max (b - m) 0
  set p := μ.real {ω | X ω ≤ a}
  set q := μ.real {ω | b ≤ X ω}
  have hint : Integrable (fun ω ↦ (X ω - m) ^ 2) μ := (hX.sub (memLp_const m)).integrable_sq
  have h : p * s ^ 2 + q * t ^ 2 ≤ ∫ ω, (X ω - m) ^ 2 ∂μ := by
    have h1 : ∫ ω, {ω | X ω ≤ a}.indicator (fun _ ↦ s ^ 2) ω +
        {ω | b ≤ X ω}.indicator (fun _ ↦ t ^ 2) ω ∂μ = p * s ^ 2 + q * t ^ 2 := by
      rw [integral_add ((integrable_const _).indicator₀ hA) ((integrable_const _).indicator₀ hB),
        integral_indicator₀ hA, integral_indicator₀ hB, setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul]
    rw [← h1]
    refine integral_mono (((integrable_const _).indicator₀ hA).add
      ((integrable_const _).indicator₀ hB)) hint fun ω ↦ ?_
    have hs (h : X ω ≤ a) : s ^ 2 ≤ (X ω - m) ^ 2 := by
      refine sq_le_sq.2 (abs_le_abs_of_nonneg (le_max_right _ _) ?_ |>.trans (abs_abs _).le)
      exact max_le ((sub_le_sub_left h m).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
        (abs_nonneg _)
    have ht (h : b ≤ X ω) : t ^ 2 ≤ (X ω - m) ^ 2 := by
      refine sq_le_sq.2 (abs_le_abs_of_nonneg (le_max_right _ _) ?_ |>.trans (abs_abs _).le)
      exact max_le ((sub_le_sub_right h m).trans (le_abs_self _)) (abs_nonneg _)
    by_cases hω : X ω ≤ a
    · have hω' : ¬ b ≤ X ω := fun h ↦ (hab.trans_le (h.trans hω)).false
      simpa [indicator, hω, hω'] using hs hω
    · by_cases hω' : b ≤ X ω
      · simpa [indicator, hω, hω'] using ht hω'
      · simpa [indicator, hω, hω'] using sq_nonneg (X ω - m)
  have hst : b - a ≤ s + t := by linarith [le_max_left (m - a) 0, le_max_left (b - m) 0]
  have hp : 0 ≤ p := measureReal_nonneg
  have hq : 0 ≤ q := measureReal_nonneg
  calc p * q * (b - a) ^ 2 ≤ p * q * (s + t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 hab.le) hst 2) (mul_nonneg hp hq)
    _ ≤ (p + q) * (p * s ^ 2 + q * t ^ 2) := by linarith [sq_nonneg (p * s - q * t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (add_nonneg hp hq)

end ProbabilityTheory
