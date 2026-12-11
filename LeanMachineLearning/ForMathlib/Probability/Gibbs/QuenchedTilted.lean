/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica

/-!
# Linearity of quenched Gibbs averages

Complements `SingleReplica`: for a disorder law `η` and Gibbs laws `μ.tilted (E z)`, the iterated
average `∫ z, ∫ a, g z a ∂(μ.tilted (E z)) ∂η` of a bounded jointly measurable observable commutes
with finite sums. This bounds quenched second moments term by term.

* `MeasureTheory.isProbabilityMeasure_tilted_of_abs_le`: the Gibbs laws are probability measures.
* `MeasureTheory.integral_integral_tilted_finset_sum`: commutation with finite sums.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α}
  {E : Ω → α → ℝ}

/-- For a jointly measurable log-density bounded by `S`, the Gibbs laws are probability
measures. -/
theorem isProbabilityMeasure_tilted_of_abs_le [IsProbabilityMeasure μ] {S : ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hS : ∀ z a, |E z a| ≤ S) (z : Ω) : IsProbabilityMeasure (μ.tilted (E z)) :=
  isProbabilityMeasure_tilted_of_ae_le (C := S)
    (hE.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (ae_of_all _ fun a => (le_abs_self _).trans (hS z a))

/-- The iterated quenched Gibbs average commutes with finite sums of bounded measurable
observables. No normalization is needed: each `μ.tilted (E z)` is zero or a probability measure. -/
theorem integral_integral_tilted_finset_sum {ι : Type*} (s : Finset ι) {η : Measure Ω}
    [IsFiniteMeasure η] (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {g : ι → Ω → α → ℝ} (hg : ∀ j, Measurable fun p : Ω × α => g j p.1 p.2) {C : ℝ}
    (hgC : ∀ j z a, |g j z a| ≤ C) :
    ∫ z, ∫ a, ∑ j ∈ s, g j z a ∂(μ.tilted (E z)) ∂η =
      ∑ j ∈ s, ∫ z, ∫ a, g j z a ∂(μ.tilted (E z)) ∂η := by
  rw [← integral_finsetSum _ fun j _ =>
    integrable_integral_tilted_of_abs_le hE (hg j) (hgC j)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact integral_finsetSum _ fun j _ => integrable_of_measurable_bound
    ((hg j).comp (measurable_const.prodMk measurable_id)) fun a => hgC j z a

end MeasureTheory
