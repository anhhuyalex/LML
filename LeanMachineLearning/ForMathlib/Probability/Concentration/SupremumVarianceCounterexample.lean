/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The weak variance is not bounded by the mean of the supremum

Let `Z = ⨆ t, ∑ i, f t i (x i)` be the supremum of a centered empirical process with
`|f t i| ≤ 1`, with weak variance `Σ²` and wimpy variance `σ²`. Theorem 11.8 of [S. Boucheron,
G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press (2013)] states
`Σ² + σ² ≤ 8 𝔼 Z + 2 σ²`. This file has a counterexample with a single summand: `x` is uniform on
twelve points, and `f t x` is `-1` for `x = t` and `1 / 11` otherwise. Then `𝔼 Z = σ² = 1 / 11` and
`Σ² = 1`. The suprema of `f` and of `-f` have very different means here; the bound with the sum of
the two means is `ProbabilityTheory.integral_iSup_sum_sq_le`.
-/

open MeasureTheory

public section

namespace ProbabilityTheory

/-- For a centered process bounded by `1`, with a single summand, `Σ² + σ²` can be larger than
`8 𝔼 Z + 2 σ²`. -/
theorem exists_eight_mul_integral_iSup_add_lt :
    ∃ (P : Measure (Fin 12)) (f : Fin 12 → Fin 12 → ℝ), IsProbabilityMeasure P ∧
      (∀ t y, |f t y| ≤ 1) ∧ (∀ t, ∫ y, f t y ∂P = 0) ∧
      8 * ∫ y, ⨆ t, f t y ∂P + 2 * ⨆ t, ∫ y, f t y ^ 2 ∂P <
        ∫ y, ⨆ t, f t y ^ 2 ∂P + ⨆ t, ∫ y, f t y ^ 2 ∂P := by
  let P : Measure (Fin 12) := uniformOn Set.univ
  let f : Fin 12 → Fin 12 → ℝ := fun t y ↦ if y = t then -1 else 1 / 11
  have hP : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (uniformOn _))
  have hint (g : Fin 12 → ℝ) : ∫ y, g y ∂P = (∑ y, g y) / 12 := by
    rw [integral_fintype .of_finite, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [P, measureReal_def, uniformOn_univ, div_eq_inv_mul]
  have h1 (y : Fin 12) : ⨆ t, f t y = 1 / 11 := by
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · simp only [f]; split_ifs <;> norm_num
    · obtain ⟨t, ht⟩ := exists_ne y
      exact (ite_eq_right ht.symm).symm.le.trans
        (le_ciSup (Set.finite_range fun t ↦ f t y).bddAbove t)
  have h2 (y : Fin 12) : ⨆ t, f t y ^ 2 = 1 := by
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · simp only [f]; split_ifs <;> norm_num
    · exact (by simp [f] : (1 : ℝ) ≤ f y y ^ 2).trans
        (le_ciSup (Set.finite_range fun t ↦ f t y ^ 2).bddAbove y)
  have h3 (t : Fin 12) : ∫ y, f t y ^ 2 ∂P = 1 / 11 := by
    have h (y : Fin 12) : f t y ^ 2 = 1 / 121 + if y = t then 120 / 121 else 0 := by
      simp only [f]; split_ifs <;> norm_num
    rw [hint]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨P, f, hP, fun t y ↦ ?_, fun t ↦ ?_, ?_⟩
  · simp only [f]; split_ifs <;> norm_num [abs_le]
  · have h (y : Fin 12) : f t y = 1 / 11 - if y = t then 12 / 11 else 0 := by
      simp only [f]; split_ifs <;> norm_num
    rw [hint]
    simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [h1, h2, h3, ciSup_const, integral_const, probReal_univ, one_smul]
    norm_num

end ProbabilityTheory
