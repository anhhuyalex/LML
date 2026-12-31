/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration

/-!
# Concentration of the longest increasing subsequence

Let `x i`, `i ∈ ι`, be independent random variables, not necessarily with the same law, let `r` be a
relation on the values, and let `L x` be the length of the longest subsequence of `x` in which every
earlier term is related to every later term. For `r a b := a < b` this is the longest strictly
increasing subsequence, and for `r a b := a ≤ b` the longest weakly increasing one. This is the size
of a largest configuration, so the theorems of `LargestConfiguration.lean` apply: the variance is at
most `E L`, the upper tail has Bernstein's form, and the lower tail is Gaussian with the variance
proxy `E L`. The bounds have the order of `√(E L)`, while the bounded difference inequality has the
order of `√|ι|`.

The order on the indices may be partial.

## Main results

* `ProbabilityTheory.variance_longestSubsequence_le`: the variance is at most the mean.
* `ProbabilityTheory.measureReal_integral_longestSubsequence_add_le`,
  `ProbabilityTheory.measureReal_longestSubsequence_le_sub_le`: the two tails.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*, Publ.
  Math. IHES 81 (1995), Theorem 7.1.2, for the deviation from the median.
-/

open Finset MeasureTheory

public section

namespace ProbabilityTheory

variable {ι β : Type*} [Fintype ι] [LT ι] [MeasurableSpace β] (P : ι → Measure β)
  [∀ i, IsProbabilityMeasure (P i)] {r : β → β → Prop} {L : (ι → β) → ℕ}

omit [Fintype ι] in
/-- The sets of points whose coordinates in a set of indices are related in order are measurable. -/
private theorem measurableSet_setOf_pairwise_lt (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (s : Finset ι) :
    MeasurableSet {x : ι → β | (s : Set ι).Pairwise fun i j ↦ i < j → r (x i) (x j)} :=
  measurableSet_setOf_pairwise (α := fun _ ↦ β) (R := fun i j a b ↦ i < j → r a b)
    (fun i j _ ↦ by by_cases h : i < j <;> simp [h, hr]) s

/-- **The variance of the length of the longest increasing subsequence** of independent random
variables is at most its mean. -/
theorem variance_longestSubsequence_le (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (hL : ∀ x, IsGreatest {n | ∃ s : Finset ι,
      (s : Set ι).Pairwise (fun i j ↦ i < j → r (x i) (x j)) ∧ #s = n} (L x)) :
    Var[fun x ↦ (L x : ℝ); Measure.pi P] ≤ ∫ x, (L x : ℝ) ∂Measure.pi P :=
  variance_le_integral_of_isGreatest P (measurableSet_setOf_pairwise_lt hr)
    (antitone_setOf_pairwise fun i j (a b : β) ↦ i < j → r a b)
    (dependsOn_setOf_pairwise fun i j (a b : β) ↦ i < j → r a b) hL

/-- **The upper tail of the length of the longest increasing subsequence.** -/
theorem measureReal_integral_longestSubsequence_add_le
    (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (hL : ∀ x, IsGreatest {n | ∃ s : Finset ι,
      (s : Set ι).Pairwise (fun i j ↦ i < j → r (x i) (x j)) ∧ #s = n} (L x))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, (L y : ℝ) ∂Measure.pi P + t ≤ L x} ≤
      Real.exp (-t ^ 2 / (2 * (∫ y, (L y : ℝ) ∂Measure.pi P + t / 3))) :=
  measureReal_integral_add_le_of_isGreatest P (measurableSet_setOf_pairwise_lt hr)
    (antitone_setOf_pairwise fun i j (a b : β) ↦ i < j → r a b)
    (dependsOn_setOf_pairwise fun i j (a b : β) ↦ i < j → r a b) hL ht

/-- **The lower tail of the length of the longest increasing subsequence** has its mean as variance
proxy. -/
theorem measureReal_longestSubsequence_le_sub_le (hr : MeasurableSet {p : β × β | r p.1 p.2})
    (hL : ∀ x, IsGreatest {n | ∃ s : Finset ι,
      (s : Set ι).Pairwise (fun i j ↦ i < j → r (x i) (x j)) ∧ #s = n} (L x))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (L x : ℝ) ≤ ∫ y, (L y : ℝ) ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * ∫ y, (L y : ℝ) ∂Measure.pi P)) :=
  measureReal_le_integral_sub_of_isGreatest P (measurableSet_setOf_pairwise_lt hr)
    (antitone_setOf_pairwise fun i j (a b : β) ↦ i < j → r a b)
    (dependsOn_setOf_pairwise fun i j (a b : β) ↦ i < j → r a b) hL ht

end ProbabilityTheory
