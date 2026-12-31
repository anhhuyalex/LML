/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two counterexamples for self-normalized deviations

## Main results

* `ProbabilityTheory.exists_measureReal_sqrt_le_le_and_sqrt_le_integral`: a tail bound
  `ℙ(Y ≥ √t) ≤ 2 e^{-t}` for all `t > 0` does not pass to the mean of `Y` with the same constant.
  So the conditional means in Lemma 12.4 of the book need a larger constant.
* `ProbabilityTheory.measureReal_integral_add_two_mul_sqrt_le_iSup_sum_zero`: for a process that
  vanishes, the event `Z ≥ 𝔼 Z + 2 √(x V)` in Theorem 12.3 of the book has probability one for all
  `x`, because the variance proxy `V` is zero.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.3 and Lemma 12.4.
-/

public section

open MeasureTheory Set Real

namespace ProbabilityTheory

/-- **A tail bound does not pass to the mean with the same constant.** For a uniformly random bit
and a suitable `Y`, `ℙ(√t ≤ Y) ≤ 2 e^{-t}` for all `t > 0`, but for some `t > 0` with `2 e^{-t} < 1`
the mean of `Y` is at least `√t`. The conditional mean of `Y` given an independent variable is the
mean of `Y`, so Lemma 12.4 of Boucheron, Lugosi and Massart fails for `Z₁ = Y`, `Z₂ = 0`,
`Z₃ = 1`. -/
theorem exists_measureReal_sqrt_le_le_and_sqrt_le_integral :
    ∃ Y : Bool → ℝ,
      (∀ t, 0 < t → (uniformOn (univ : Set Bool)).real {b | √t ≤ Y b} ≤ 2 * exp (-t)) ∧
      ∃ t, 0 < t ∧ 2 * exp (-t) < 1 ∧ √t ≤ ∫ b, Y b ∂uniformOn (univ : Set Bool) := by
  have hl : 0 < log 2 := log_pos one_lt_two
  set Y : Bool → ℝ := fun b ↦ if b then √(2 * log 2) else √(log 2) with hY
  have hlt : √(log 2) < √(2 * log 2) := sqrt_lt_sqrt hl.le (by linarith)
  have hint : ∫ b, Y b ∂uniformOn (univ : Set Bool) = (√(2 * log 2) + √(log 2)) / 2 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]
    simp [hY]
    ring
  refine ⟨Y, fun t ht ↦ ?_, (∫ b, Y b ∂uniformOn (univ : Set Bool)) ^ 2, ?_, ?_, ?_⟩
  · have hexp {s : ℝ} (hs : t ≤ s) : 2 * exp (-s) ≤ 2 * exp (-t) := by gcongr
    by_cases h1 : t ≤ log 2
    · refine measureReal_le_one.trans (le_trans (le_of_eq ?_) (hexp h1))
      rw [exp_neg, exp_log two_pos, mul_inv_cancel₀ two_ne_zero]
    · have hf : false ∉ {b | √t ≤ Y b} := by
        simpa [hY] using sqrt_lt_sqrt hl.le (not_le.1 h1)
      by_cases h2 : t ≤ 2 * log 2
      · have hsub : {b | √t ≤ Y b} ⊆ {true} := fun b hb ↦ by
          cases b
          · exact absurd hb hf
          · rfl
        refine (measureReal_mono hsub).trans (le_trans (le_of_eq ?_) (hexp h2))
        have h4 : exp (-(2 * log 2)) = 1 / 4 := by
          rw [exp_neg, two_mul, exp_add, exp_log two_pos]
          norm_num
        rw [h4, measureReal_def, uniformOn_univ]
        norm_num
      · have hemp : {b | √t ≤ Y b} = ∅ := eq_empty_of_forall_notMem fun b hb ↦ by
          cases b
          · exact hf hb
          · refine not_le.2 (sqrt_lt_sqrt (by positivity) (not_le.1 h2)) ?_
            simpa [hY] using hb
        rw [hemp, measureReal_empty]
        positivity
  · rw [hint]
    positivity
  · have h1 : log 2 < (∫ b, Y b ∂uniformOn (univ : Set Bool)) ^ 2 := by
      rw [hint]
      exact lt_sq_of_sqrt_lt (by linarith only [hlt])
    calc 2 * exp (-(∫ b, Y b ∂uniformOn (univ : Set Bool)) ^ 2) < 2 * exp (-log 2) := by gcongr
      _ = 1 := by rw [exp_neg, exp_log two_pos, mul_inv_cancel₀ two_ne_zero]
  · rw [sqrt_sq (by rw [hint]; positivity)]

/-- **The variance proxy can vanish**: for the process that is zero, the event of Theorem 12.3 of
Boucheron, Lugosi and Massart has probability one for every `x`. -/
theorem measureReal_integral_add_two_mul_sqrt_le_iSup_sum_zero {ι T Z : Type*} [Fintype ι]
    [MeasurableSpace Z] (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)] (x : ℝ) :
    (Measure.pi μ).real {_z | (∫ _z, (⨆ _t : T, ∑ _i : ι, (0 : ℝ)) ∂Measure.pi μ) +
      2 * √(x * ∫ _z, (⨆ _t : T, ∑ _i : ι, ((0 : ℝ) - 0) ^ 2) ∂Measure.pi μ) ≤
        ⨆ _t : T, ∑ _i : ι, (0 : ℝ)} = 1 := by
  simp

end ProbabilityTheory
