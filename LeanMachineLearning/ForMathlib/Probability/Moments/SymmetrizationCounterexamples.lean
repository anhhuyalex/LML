/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds

/-!
# Optimality of symmetrization and contraction

The factor `1 / 2` in the contraction principle for the largest absolute value of a Rademacher
process is optimal. Symmetrization increases the mean of the largest absolute value of a centered
process by at most the factor `2`; without the absolute values, there is no such factor at all.

## Main results

* `ProbabilityTheory.exists_mul_integral_iSup_lt_integral_iSup_labelSign_mul`: no constant works
  without absolute values.
* `ProbabilityTheory.exists_sum_iSup_abs_sum_labelSign_mul_eq_two_mul`: the factor `1 / 2` in the
  contraction principle.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 11.4 and 11.9.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer (1991), Theorem 4.12.
-/

open MeasureTheory TauCeti

public section

namespace ProbabilityTheory

/-- **No symmetrization from below without absolute values** (Boucheron, Lugosi and Massart,
Exercise 11.4, in a stronger form): for every constant `C` there is a centered process with a single
summand such that the mean supremum with a random sign is larger than `C` times the mean
supremum. -/
theorem exists_mul_integral_iSup_lt_integral_iSup_labelSign_mul (C : ℝ) :
    ∃ (n : ℕ) (P : Measure (Fin n)) (f : Fin n → Fin n → ℝ), IsProbabilityMeasure P ∧
      (∀ t, ∫ y, f t y ∂P = 0) ∧
      C * ∫ y, ⨆ t, f t y ∂P <
        (2 : ℝ)⁻¹ * ∑ s : Bool, ∫ y, ⨆ t, labelSign s * f t y ∂P := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  let P : Measure (Fin (n + 2)) := uniformOn Set.univ
  let f : Fin (n + 2) → Fin (n + 2) → ℝ := fun t y ↦ if y = t then -(n + 1) else 1
  have hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (uniformOn _))
  have h1 (y : Fin (n + 2)) : ⨆ t, f t y = 1 := by
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · simp only [f]
      split_ifs <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · obtain ⟨t, ht⟩ := exists_ne y
      exact (ite_eq_right ht.symm).symm.le.trans
        (le_ciSup (Set.finite_range fun t ↦ f t y).bddAbove t)
  have h2 (y : Fin (n + 2)) : ⨆ t, -f t y = n + 1 := by
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · simp only [f]
      split_ifs <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · exact (by simp [f] : (n + 1 : ℝ) ≤ -f y y).trans
        (le_ciSup (Set.finite_range fun t ↦ -f t y).bddAbove y)
  refine ⟨n + 2, P, f, hP, fun t ↦ ?_, ?_⟩
  · have h (y : Fin (n + 2)) : f t y = 1 - if y = t then (n + 2 : ℝ) else 0 := by
      simp only [f]
      split_ifs <;> ring
    simp [P, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul, h]
  · simp only [Fintype.sum_bool, labelSign_true, labelSign_false, one_mul, neg_one_mul, h1, h2,
      integral_const, probReal_univ, one_smul]
    linarith

/-- **The factor `1 / 2` in the contraction principle is optimal** (Boucheron, Lugosi and Massart,
Exercise 11.9): there are coefficients `u` with smaller increments and absolute values than `v`,
such that the average over the signs of `⨆ t, |∑ i, σ i * u t i|` is twice the average for `v`. -/
theorem exists_sum_iSup_abs_sum_labelSign_mul_eq_two_mul :
    ∃ u v : Bool → Bool → ℝ, (∀ i s t, |u s i - u t i| ≤ |v s i - v t i|) ∧
      (∀ i t, |u t i| ≤ |v t i|) ∧
      ∑ σ : Bool → Bool, ⨆ t, |∑ i, labelSign (σ i) * u t i| =
        2 * ∑ σ : Bool → Bool, ⨆ t, |∑ i, labelSign (σ i) * v t i| ∧
      0 < ∑ σ : Bool → Bool, ⨆ t, |∑ i, labelSign (σ i) * v t i| := by
  refine ⟨fun t i ↦ if i then labelSign t else -1, fun t _ ↦ labelSign t, ?_, ?_, ?_⟩
  · rintro (_ | _) (_ | _) (_ | _) <;> norm_num
  · rintro (_ | _) (_ | _) <;> norm_num
  · simp only [ciSup_bool_eq_sup, Fintype.sum_bool,
      ← Equiv.sum_comp (Equiv.boolArrowEquivProd Bool).symm,
      Fintype.sum_prod_type]
    norm_num

end ProbabilityTheory
