/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp

/-!
# Markov's inequality for exponential moments

This is Chernoff's bound for a function with values in `[0, ∞]` and for a bound of its integral that
may be infinite.

## Main results

* `MeasureTheory.measure_le_mul_ofReal_exp_neg`
-/

public section

open Real
open scoped ENNReal

namespace MeasureTheory

/-- **Chernoff's bound**: if the integral of `G` is at most `N K` and `G` is at least `exp a` on a
set, then the measure of the set is at most `N K exp (-a)`. Here `N` may be infinite. -/
theorem measure_le_mul_ofReal_exp_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → ℝ≥0∞} (hG : AEMeasurable G μ) {N : ℝ≥0∞} {K a : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ ω, G ω ∂μ ≤ N * ENNReal.ofReal K) {s : Set Ω}
    (hs : ∀ᵐ ω ∂μ, ω ∈ s → ENNReal.ofReal (exp a) ≤ G ω) :
    μ s ≤ N * ENNReal.ofReal (K * exp (-a)) := by
  refine (measure_mono_ae (t := {ω | ENNReal.ofReal (exp a) ≤ G ω})
    (Filter.eventuallySubset_iff.2 hs)).trans ?_
  have hM := (mul_meas_ge_le_lintegral₀ hG (ENNReal.ofReal (exp a))).trans h
  have hK' : N * ENNReal.ofReal (K * exp (-a)) =
      N * ENNReal.ofReal K / ENNReal.ofReal (exp a) := by
    simp only [exp_neg, ENNReal.ofReal_mul hK, ENNReal.ofReal_inv_of_pos (exp_pos _),
      div_eq_mul_inv, mul_assoc]
  rw [hK', ENNReal.le_div_iff_mul_le (.inl (by simp [exp_pos])) (.inl (by simp)), mul_comm]
  exact hM

end MeasureTheory
