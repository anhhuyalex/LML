/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Kernel.Basic

/-!
# Random probability measures with countably many atoms

Random weights `w i ω` with sum one and random points `x i ω` define a random probability measure
`∑ i, w i ω δ_{x i ω}`. If the weights only have sum one almost surely, the measure has to be
changed on a null set to get a Markov kernel.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- **Random probability measures with countably many atoms.**  If the measurable random weights
`w i` have sum one almost surely, then for measurable random points `x i` there is a Markov kernel
that is almost surely equal to `∑ i, w i ω δ_{x i ω}`. -/
theorem exists_isMarkovKernel_sum_smul_dirac {Ω ι X : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace X] [Nonempty X] {P : Measure Ω} {w : ι → Ω → ℝ≥0∞} (hw : ∀ i, Measurable (w i))
    {x : ι → Ω → X} (hx : ∀ i, Measurable (x i)) (h1 : ∀ᵐ ω ∂P, ∑' i, w i ω = 1) :
    ∃ κ : Kernel Ω X, IsMarkovKernel κ ∧
      ∀ᵐ ω ∂P, κ ω = Measure.sum fun i => w i ω • Measure.dirac (x i ω) := by
  classical
  have hA : MeasurableSet {ω | ∑' i, w i ω = 1} := (Measurable.tsum hw) (measurableSet_singleton 1)
  let κ₀ : Kernel Ω X := ⟨fun ω => Measure.sum fun i => w i ω • Measure.dirac (x i ω),
    Measure.measurable_of_measurable_coe _ fun t ht => by
      simp only [Measure.sum_apply _ ht, smul_apply, smul_eq_mul]
      exact Measurable.tsum fun i => (hw i).mul
        ((Measure.measurable_coe ht).comp (Measure.measurable_dirac.comp (hx i)))⟩
  refine ⟨Kernel.piecewise hA κ₀ (Kernel.const Ω (Measure.dirac (Classical.arbitrary X))),
    ⟨fun ω => ?_⟩, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with h
    · exact (CompleteLattice.summable.hasSum_iff.2 h).isProbabilityMeasure_sum_dirac_ennreal
    · infer_instance
  · filter_upwards [h1] with ω hω
    rw [Kernel.piecewise_apply, ite_eq_left (show ω ∈ {ω | ∑' i, w i ω = 1} from hω)]
    rfl

end ProbabilityTheory
