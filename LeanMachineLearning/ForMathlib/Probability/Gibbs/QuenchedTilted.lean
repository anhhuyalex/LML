/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Linearity of quenched Gibbs averages

Complements `SingleReplica`: for a disorder law `η` and Gibbs laws `μ.tilted (E z)`, the iterated
average `∫ z, ∫ a, g z a ∂(μ.tilted (E z)) ∂η` of a bounded jointly measurable observable commutes
with finite sums. This bounds quenched second moments term by term.

* `MeasureTheory.integral_integral_tilted_finset_sum`: commutation with finite sums;
* `MeasureTheory.integral_integral_tilted_le_card_mul_add`: a termwise bound for an observable
  dominated by a finite sum.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α}
  {E : Ω → α → ℝ}

/-- The iterated quenched Gibbs average commutes with finite sums of bounded measurable
observables. No normalization is needed: each `μ.tilted (E z)` is zero or a probability measure. -/
theorem integral_integral_tilted_finset_sum {ι : Type*} (s : Finset ι) {η : Measure Ω}
    [IsFiniteMeasure η] (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {g : ι → Ω → α → ℝ} (hg : ∀ j, Measurable fun p : Ω × α => g j p.1 p.2) {C : ℝ}
    (hgC : ∀ j z a, |g j z a| ≤ C) :
    ∫ z, ∫ a, ∑ j ∈ s, g j z a ∂(μ.tilted (E z)) ∂η =
      ∑ j ∈ s, ∫ z, ∫ a, g j z a ∂(μ.tilted (E z)) ∂η := by
  exact integral_integral_finset_sum_dep η (fun z => μ.tilted (E z)) s g
    (fun j _ z => integrable_of_measurable_bound
      ((hg j).comp (measurable_const.prodMk measurable_id)) fun a => hgC j z a)
    fun j _ => integrable_integral_tilted_of_abs_le hE (hg j) (hgC j)

/-- **Termwise bound of a quenched Gibbs average.** If `F ≤ ∑ j, T j + b` pointwise and the
quenched Gibbs average of every `T j` is at most `K`, that of `F` is at most `card ι * K + b`. -/
theorem integral_integral_tilted_le_card_mul_add {ι : Type*} [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {F : Ω → α → ℝ} {T : ι → Ω → α → ℝ}
    (hF : Measurable fun p : Ω × α => F p.1 p.2)
    (hT : ∀ j, Measurable fun p : Ω × α => T j p.1 p.2) {A C b K : ℝ} (hFA : ∀ ω a, |F ω a| ≤ A)
    (hTC : ∀ j ω a, |T j ω a| ≤ C) (h : ∀ ω a, F ω a ≤ ∑ j, T j ω a + b)
    (hK : ∀ j, ∫ ω, ∫ a, T j ω a ∂(μ.tilted (E ω)) ∂P ≤ K) :
    ∫ ω, ∫ a, F ω a ∂(μ.tilted (E ω)) ∂P ≤ Fintype.card ι * K + b := by
  refine (integral_integral_tilted_le_add hE hprob hF (Finset.measurable_sum _ fun j _ => hT j)
    hFA (fun ω a => Finset.abs_sum_le_card_mul_of_abs_le _ fun j => hTC j ω a) h).trans ?_
  rw [integral_integral_tilted_finset_sum Finset.univ hE hT hTC]
  gcongr
  exact (Finset.sum_le_sum fun j _ => hK j).trans_eq (by simp)

end MeasureTheory
