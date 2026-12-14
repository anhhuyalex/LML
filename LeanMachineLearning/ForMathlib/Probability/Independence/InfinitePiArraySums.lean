/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Sums over the first `n I` entries of the rows of an i.i.d. array

For an i.i.d. array `τ : M × ℕ → T` of law `ν` (`infinitePi`), the expectation of a sum, over rows
`I` satisfying a predicate `s` and the first `n I` entries of the row, of a function `g` of one
entry is the number of such entries times `∫ g dν`. This is the "independence of the marks from
the counts" step used for the weights of Talagrand's Proposition 6.4.4.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace MeasureTheory.Measure

variable {M T : Type*} [Fintype M] [MeasurableSpace T]

/-- **Expected sum over the entries `(I, a)`, `s I`, `a < n I`, of an i.i.d. array.** -/
theorem lintegral_sum_sum_range_ite_infinitePi (ν : Measure T) [IsProbabilityMeasure ν]
    {g : T → ℝ≥0∞} (hg : Measurable g) (n : M → ℕ) (s : M → Prop) [DecidablePred s] :
    ∫⁻ τ, ∑ I, ∑ a ∈ range (n I), (if s I then g (τ (I, a)) else 0)
        ∂infinitePi (fun _ : M × ℕ => ν) =
      ((∑ I, if s I then n I else 0 : ℕ) : ℝ≥0∞) * ∫⁻ t, g t ∂ν := by
  have hm : ∀ (I : M) (a : ℕ), Measurable fun τ : M × ℕ → T => if s I then g (τ (I, a)) else 0 :=
    fun I a => by
    by_cases h : s I
    · simp only [h, ↓reduceIte]
      exact hg.comp (measurable_pi_apply (I, a))
    · simp [h]
  rw [lintegral_finsetSum _ fun I _ => Finset.measurable_sum _ fun a _ => hm I a]
  simp only [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [lintegral_finsetSum _ fun a _ => hm I a]
  by_cases h : s I
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_congr rfl fun a _ => (measurePreserving_eval_infinitePi
      (fun _ : M × ℕ => ν) (I, a)).lintegral_comp hg]
    simp
  · simp [h]

end MeasureTheory.Measure
