/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# Two conditions in moment inequalities that cannot be removed

The first example is a constant function with a negative mean. It shows that a bound for the norm
of `Z` by `E Z` and the size of the changes of `Z` needs the absolute value of `E Z`.

The second example is a conditional Rademacher average `Z = E_ε ⨆ t, ‖∑ i, ε i • f i t‖` for a
family of functions with values `0` and `-1`. The largest value of the functions is `0`, but `Z` is
not constant. Hence the deviation of `Z` cannot be bounded by the largest value without an absolute
value.

## Main results

* `ProbabilityTheory.not_eLpNorm_le_integral_of_const_neg_one`: the first example.
* `ProbabilityTheory.eLpNorm_posPart_rademacherAverage_ne_zero_of_sup_eq_zero`: the second example.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 15.4 and 15.15.
-/

public section

open MeasureTheory Function Set Filter
open scoped ENNReal

namespace ProbabilityTheory

/-- The constant function `Z = -1` does not change with the variables, but its norm is not at most
its mean. The second bound of Theorem 15.4 of Boucheron, Lugosi and Massart, for `c = 0`, states
that it is; the bound is correct with `|E Z|`. -/
theorem not_eLpNorm_le_integral_of_const_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ} (hq : 0 < q) :
    ¬ eLpNorm (fun _ : Ω => (-1 : ℝ)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (∫ _, (-1 : ℝ) ∂P) := by
  rw [eLpNorm_const_of_isProbabilityMeasure _ (ENNReal.ofReal_pos.2 hq).ne']
  simp

/-- **The largest value does not bound a conditional Rademacher average.** Let `x` be a random point
of `Bool` that has both values with positive probability, and consider the two functions `0` and
`-1_{x = true}`. Their largest value is `0` for each `x`, but the positive part of `Z - E Z` is not
zero for `Z = E_ε ⨆ t, |ε * f t x|`. -/
theorem eLpNorm_posPart_rademacherAverage_ne_zero_of_sup_eq_zero {P : Measure Bool}
    [IsProbabilityMeasure P] (h1 : P {true} ≠ 0) (h2 : P {false} ≠ 0) {q : ℝ≥0∞} (hq : q ≠ 0) :
    let f : Bool → Bool → ℝ := fun t x => if t && x then -1 else 0
    let Z : Bool → ℝ := fun x => ∫ ε, ⨆ t, |ε * f t x| ∂TauCeti.Probability.rademacherMeasure
    (∀ x, ⨆ t, f t x = 0) ∧ eLpNorm (fun x => max (Z x - ∫ y, Z y ∂P) 0) q P ≠ 0 := by
  intro f Z
  have hbdd (g : Bool → ℝ) : BddAbove (range g) := (finite_range g).bddAbove
  refine ⟨fun x => le_antisymm (ciSup_le fun t => ?_) ?_, ?_⟩
  · cases t <;> cases x <;> simp [f]
  · exact (le_of_eq (by simp [f])).trans (le_ciSup (hbdd fun t => f t x) false)
  have hZ (x : Bool) : Z x = if x then 1 else 0 := by
    have h : ∀ᵐ ε ∂TauCeti.Probability.rademacherMeasure,
        ⨆ t, |ε * f t x| = if x then (1 : ℝ) else 0 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_rademacherMeasure] with ε hε
      have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      refine le_antisymm (ciSup_le fun t => ?_) ?_
      · cases t <;> cases x <;> simp [f, hε1]
      · refine le_trans (le_of_eq ?_) (le_ciSup (hbdd fun t => |ε * f t x|) true)
        cases x <;> simp [f, hε1]
    rw [show Z x = _ from integral_congr_ae h]
    simp
  have hm : ∫ y, Z y ∂P < 1 := by
    have h := probReal_add_probReal_compl (μ := P) (measurableSet_singleton true)
    have hc : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
    have h0 : 0 < P.real {false} := ENNReal.toReal_pos h2 (measure_ne_top _ _)
    rw [hc] at h
    simp only [hZ]
    rw [integral_fintype .of_finite]
    simp
    linarith
  intro h
  rw [eLpNorm_eq_zero_iff hq] at h
  have hx := (ae_iff_of_countable.1 h) true h1
  simp only [hZ, ite_true, Pi.zero_apply, max_eq_right_iff] at hx
  simp only [hZ] at hm
  linarith

end ProbabilityTheory
