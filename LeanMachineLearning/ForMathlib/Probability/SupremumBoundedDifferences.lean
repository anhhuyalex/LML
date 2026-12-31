/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import TauCeti.Probability.McDiarmid.Basic

/-!
# Suprema of functions with bounded differences

If all functions `F t`, `t ∈ T`, of independent variables have the same bounded differences, then
their supremum has them too, so McDiarmid's inequality applies to it. For the averages of bounded
functions this gives the concentration of uniform deviations, for example of the difference between
empirical frequencies and probabilities, uniformly over a class of sets.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_iSup_of_bounded_differences`: McDiarmid's inequality for a
  supremum.
* `ProbabilityTheory.hasSubgaussianMGF_iSup_abs_average_sub`: uniform deviations of averages.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.8.
-/

open MeasureTheory
open scoped NNReal

public section

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι] [Countable T] [Nonempty T]

/-- **McDiarmid's inequality for a supremum.** If a change of the coordinate `i` changes every
`F t` by at most `c i`, then `⨆ t, F t` is sub-Gaussian about its mean with the variance proxy
`∑ i, c i ² / 4`, which does not depend on the number of functions. -/
theorem hasSubgaussianMGF_iSup_of_bounded_differences {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] {F : T → (∀ i, β i) → ℝ}
    (hF : ∀ t, Measurable (F t)) {c : ι → ℝ}
    (h : ∀ t i, ∀ x y : ∀ i, β i, (∀ j, j ≠ i → x j = y j) → |F t x - F t y| ≤ c i) :
    HasSubgaussianMGF (fun x ↦ (⨆ t, F t x) - ∫ y, ⨆ t, F t y ∂Measure.pi ν)
      (∑ i, (c i).toNNReal ^ 2 / 4) (Measure.pi ν) :=
  TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences ν _ (.iSup hF) c
    fun i x y hxy ↦ abs_iSup_sub_iSup_le fun t ↦ h t i x y hxy

/-- **Uniform deviations of averages.** Let `x i`, `i ∈ ι`, be independent, let `f t` be functions
with an oscillation of at most `w`, and let `p t` be real numbers. Then
`⨆ t, |(∑ i, f t (x i)) / |ι| - p t|` is sub-Gaussian about its mean with the variance proxy
`w² / (4 |ι|)`. For the indicators of a class of sets and their probabilities `p t` this is the
uniform deviation of the empirical frequencies. -/
theorem hasSubgaussianMGF_iSup_abs_average_sub {β : Type*} [MeasurableSpace β] (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (ν i)] {f : T → β → ℝ} (hf : ∀ t, Measurable (f t)) (p : T → ℝ)
    {w : ℝ≥0} (hw : ∀ t u v, |f t u - f t v| ≤ w) :
    HasSubgaussianMGF (fun x ↦ (⨆ t, |(∑ i, f t (x i)) / Fintype.card ι - p t|) -
        ∫ y, ⨆ t, |(∑ i, f t (y i)) / Fintype.card ι - p t| ∂Measure.pi ν)
      (w ^ 2 / (4 * Fintype.card ι)) (Measure.pi ν) := by
  convert hasSubgaussianMGF_iSup_of_bounded_differences ν
    (F := fun t x ↦ |(∑ i, f t (x i)) / Fintype.card ι - p t|)
    (c := fun _ ↦ w / Fintype.card ι) (fun t ↦ ?_) fun t i x y hxy ↦ ?_ using 1
  · rcases isEmpty_or_nonempty ι with h | h
    · simp
    · have : (Fintype.card ι : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← NNReal.coe_natCast, ← NNReal.coe_div, Real.toNNReal_coe]
      field
  · have := hf t
    fun_prop
  · refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← sub_div, ← Finset.sum_sub_distrib]
    rw [abs_div, Nat.abs_cast]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hxy j hj, sub_self]) (by simp)]
    gcongr
    exact hw t _ _

end ProbabilityTheory
