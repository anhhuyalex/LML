/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica

/-!
# Linearity of quenched Gibbs averages

Complements `SingleReplica`: for a disorder law `η` and Gibbs laws `μ.tilted (E z)` with a jointly
measurable log-density bounded in the sup norm, the iterated average
`∫ z, ∫ a, g z a ∂(μ.tilted (E z)) ∂η` of a bounded jointly measurable observable commutes with
finite sums and constants. These routine facts bound quenched second moments term by term.

* `MeasureTheory.isProbabilityMeasure_tilted_of_abs_le`: the Gibbs laws are probability measures.
* `MeasureTheory.integral_integral_tilted_finset_sum`: commutation with finite sums.
* `MeasureTheory.integral_integral_tilted_const_mul`, `integral_integral_tilted_const`:
  homogeneity and constants.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α}
  [IsProbabilityMeasure μ] {E : Ω → α → ℝ} {S : ℝ}

/-- For a jointly measurable log-density bounded by `S`, the Gibbs laws are probability
measures. -/
theorem isProbabilityMeasure_tilted_of_abs_le (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hS : ∀ z a, |E z a| ≤ S) (z : Ω) : IsProbabilityMeasure (μ.tilted (E z)) :=
  isProbabilityMeasure_tilted_of_ae_le (C := S)
    (hE.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (ae_of_all _ fun a => (le_abs_self _).trans (hS z a))

/-- The iterated quenched Gibbs average commutes with finite sums of bounded measurable
observables. -/
theorem integral_integral_tilted_finset_sum {ι : Type*} (s : Finset ι) {η : Measure Ω}
    [IsFiniteMeasure η] (hE : Measurable fun p : Ω × α => E p.1 p.2) (hS : ∀ z a, |E z a| ≤ S)
    {g : ι → Ω → α → ℝ} (hg : ∀ j, Measurable fun p : Ω × α => g j p.1 p.2) {C : ℝ}
    (hgC : ∀ j z a, |g j z a| ≤ C) :
    ∫ z, ∫ a, ∑ j ∈ s, g j z a ∂(μ.tilted (E z)) ∂η =
      ∑ j ∈ s, ∫ z, ∫ a, g j z a ∂(μ.tilted (E z)) ∂η := by
  have hprob := isProbabilityMeasure_tilted_of_abs_le (μ := μ) hE hS
  rw [← integral_finsetSum _ fun j _ =>
    integrable_integral_tilted_of_abs_le hE (hg j) hprob (hgC j)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have := hprob z
  exact integral_finsetSum _ fun j _ => integrable_of_measurable_bound
    ((hg j).comp (measurable_const.prodMk measurable_id)) fun a => hgC j z a

omit [IsProbabilityMeasure μ] in
/-- The iterated quenched Gibbs average is homogeneous. -/
theorem integral_integral_tilted_const_mul {η : Measure Ω} (r : ℝ) (g : Ω → α → ℝ) :
    ∫ z, ∫ a, r * g z a ∂(μ.tilted (E z)) ∂η = r * ∫ z, ∫ a, g z a ∂(μ.tilted (E z)) ∂η := by
  simp_rw [integral_const_mul]

/-- The iterated quenched Gibbs average of a constant is that constant. -/
theorem integral_integral_tilted_const {η : Measure Ω} [IsProbabilityMeasure η]
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (hS : ∀ z a, |E z a| ≤ S) (r : ℝ) :
    ∫ z, ∫ _a, r ∂(μ.tilted (E z)) ∂η = r := by
  have h : ∀ z, ∫ _a, r ∂(μ.tilted (E z)) = r := fun z => by
    have := isProbabilityMeasure_tilted_of_abs_le (μ := μ) hE hS z
    simp
  simp_rw [h]
  simp

end MeasureTheory
