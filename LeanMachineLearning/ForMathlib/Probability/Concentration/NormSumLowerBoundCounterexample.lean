/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The first moment is not bounded below by the second moment

A centered variable with second moment `1` can have a first absolute moment as small as desired. So
the lower bound `𝔼 ‖∑ i, Y i‖ ≥ c * √(∑ i, 𝔼 ‖Y i‖ ^ 2)` is false without a condition on the largest
summand, and the condition `𝔼 max_i ‖Y i‖ ^ 2 ≤ V / K ^ 2`, where `V = ∑ i, 𝔼 ‖Y i‖ ^ 2`, does not
help for `K ≤ 1`.

## Main results

* `ProbabilityTheory.exists_integral_sq_eq_one_and_integral_abs_eq_inv`: the law.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.19.
-/

open MeasureTheory

public section

namespace ProbabilityTheory

/-- **The first moment of a centered variable with second moment one can be small**: for `1 ≤ M`
there is a probability measure with mean `0`, second moment `1` and first absolute moment `M⁻¹`. It
gives the mass `1 / (2 * M ^ 2)` to each of the points `M` and `-M`, and the rest to `0`. -/
theorem exists_integral_sq_eq_one_and_integral_abs_eq_inv {M : ℝ} (hM : 1 ≤ M) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable (fun x ↦ x ^ 2) P ∧ ∫ x, x ∂P = 0 ∧
      ∫ x, x ^ 2 ∂P = 1 ∧ ∫ x, |x| ∂P = M⁻¹ := by
  have hM0 : 0 < M := by linarith
  have hq : 0 ≤ 1 - 1 / M ^ 2 := sub_nonneg.2 ((div_le_one (by positivity)).2 (one_le_pow₀ hM))
  have hp : 0 ≤ 1 / (2 * M ^ 2) := by positivity
  let P : Measure ℝ := ENNReal.ofReal (1 / (2 * M ^ 2)) • (Measure.dirac M + Measure.dirac (-M)) +
    ENNReal.ofReal (1 - 1 / M ^ 2) • Measure.dirac 0
  have hint (f : ℝ → ℝ) : Integrable f P :=
    ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
      ENNReal.ofReal_ne_top |>.add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hI (f : ℝ → ℝ) :
      ∫ x, f x ∂P = 1 / (2 * M ^ 2) * (f M + f (-M)) + (1 - 1 / M ^ 2) * f 0 := by
    have h (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
    rw [integral_add_measure (((h _).add_measure (h _)).smul_measure ENNReal.ofReal_ne_top)
      ((h _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_add_measure (h _) (h _)]
    simp only [integral_dirac, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul]
  refine ⟨P, ⟨?_⟩, hint _, ?_, ?_, ?_⟩
  · simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    calc ENNReal.ofReal (1 / (2 * M ^ 2)) * (1 + 1) + ENNReal.ofReal (1 - 1 / M ^ 2)
        = ENNReal.ofReal (1 / (2 * M ^ 2) * 2 + (1 - 1 / M ^ 2)) := by
          rw [one_add_one_eq_two, ENNReal.ofReal_add (by positivity) hq, ENNReal.ofReal_mul hp,
            ENNReal.ofReal_ofNat]
      _ = 1 := by
          rw [ENNReal.ofReal_eq_one]
          field_simp
          ring
  · rw [hI]
    ring
  · rw [hI]
    field_simp
    ring
  · rw [hI, abs_neg, abs_of_pos hM0, abs_zero]
    field_simp
    ring

end ProbabilityTheory
