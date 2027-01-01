/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds

/-!
# Counterexamples for the variance of a supremum

Let `Z = ⨆ t, ∑ i, f t i (x i)` be the supremum of a centered empirical process with
`|f t i| ≤ 1`, with weak variance `Σ²` and wimpy variance `σ²`. Theorem 11.8 of [S. Boucheron,
G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press (2013)] states
`Σ² + σ² ≤ 8 𝔼 Z + 2 σ²`. This file has a counterexample with a single summand: `x` is uniform on
twelve points, and `f t x` is `-1` for `x = t` and `1 / 11` otherwise. Then `𝔼 Z = σ² = 1 / 11` and
`Σ² = 1`. The suprema of `f` and of `-f` have very different means here; the bound with the sum of
the two means is `ProbabilityTheory.integral_iSup_sum_sq_le`.

The file also has two centered functions whose maximum has a larger variance than each of them, so
the wimpy variance alone does not bound the variance of a supremum (Exercise 11.1).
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
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul, inv_mul_eq_div]
    norm_num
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

/-- **The variance of a supremum is not bounded by the wimpy variance** (Boucheron, Lugosi and
Massart, Exercise 11.1): there are two centered functions of one variable such that each has a
smaller variance than their maximum. -/
theorem exists_forall_variance_lt_variance_iSup :
    ∃ (P : Measure (Fin 4)) (f : Bool → Fin 4 → ℝ), IsProbabilityMeasure P ∧
      (∀ t, ∫ y, f t y ∂P = 0) ∧
      (∀ t, Var[f t; P] < Var[fun y ↦ ⨆ t, f t y; P]) := by
  let P : Measure (Fin 4) := uniformOn Set.univ
  let f : Bool → Fin 4 → ℝ := fun t ↦ if t then ![3, -1, -1, -1] else ![-1, 3, -1, -1]
  have hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (uniformOn _))
  have hs : (fun y ↦ ⨆ t, f t y) = ![3, 3, -1, -1] := by
    funext y
    rw [ciSup_bool_eq_sup]
    fin_cases y <;> norm_num [f]
  have hm (g : Fin 4 → ℝ) : AEMeasurable g P := (measurable_of_finite g).aemeasurable
  refine ⟨P, f, hP, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
    cases t <;> norm_num [f, Fin.sum_univ_four]
  · rw [hs, variance_eq_integral (hm _), variance_eq_integral (hm _)]
    simp only [P, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
    cases t <;> norm_num [f, Fin.sum_univ_four]

end ProbabilityTheory
