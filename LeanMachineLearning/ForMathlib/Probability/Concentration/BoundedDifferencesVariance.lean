/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Variance
import TauCeti.Probability.McDiarmid.Independent

/-!
# The variance of a function with bounded differences

If changing the `i`-th argument of `f` changes its value by at most `c i`, and the variables `X i`
are independent, then the variance of `f (X)` is at most `(∑ i, c i ^ 2) / 4`. This follows from
McDiarmid's inequality in the form of a sub-Gaussian moment generating function.

## Main results

* `ProbabilityTheory.iIndepFun.variance_le_of_bounded_differences`: the bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 3.2.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **The variance under bounded differences.** Let the variables `X i` be independent and let `f`
be a measurable function whose value changes by at most `c i` when only the `i`-th argument changes.
Then the variance of `f (X)` is at most `(∑ i, c i ^ 2) / 4`. -/
theorem iIndepFun.variance_le_of_bounded_differences {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {X : ∀ i, Ω → β i}
    (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {f : (∀ i, β i) → ℝ} (hf : Measurable f)
    (c : ι → ℝ≥0)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) :
    Var[fun ω ↦ f fun i ↦ X i ω; P] ≤ (∑ i, (c i : ℝ) ^ 2) / 4 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine (h.hasSubgaussianMGF_of_bounded_differences hX f hf c hbd).variance_le.trans_eq ?_
  push_cast
  rw [Finset.sum_div]

end ProbabilityTheory
