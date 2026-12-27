/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional expectations on a product space

## Main results

* `MeasureTheory.condExp_prod_comap_fst`: the conditional expectation given the first coordinate is
  the integral over the second coordinate.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.3.
-/

public section

open Set

namespace MeasureTheory

/-- The conditional expectation on a product space, given the first coordinate, is the integral over
the second coordinate. -/
theorem condExp_prod_comap_fst {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsProbabilityMeasure ν] {f : α × β → E}
    (hf : Integrable f (μ.prod ν)) :
    (μ.prod ν)[f | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ.prod ν]
      fun p => ∫ y, f (p.1, y) ∂ν := by
  have hg : Integrable (fun p : α × β => ∫ y, f (p.1, y) ∂ν) (μ.prod ν) :=
    hf.integral_prod_left.comp_fst ν
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf
    (fun _ _ _ => hg.integrableOn) ?_ ?_).symm
  · rintro _ ⟨s, hs, rfl⟩ -
    rw [← prod_univ, setIntegral_prod _ hg.integrableOn, setIntegral_prod _ hf.integrableOn]
    simp
  · obtain ⟨g, hg1, hg2⟩ := hf.integral_prod_left.aestronglyMeasurable
    exact ⟨g ∘ Prod.fst, hg1.comp_measurable (comap_measurable _),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hg2⟩

end MeasureTheory
