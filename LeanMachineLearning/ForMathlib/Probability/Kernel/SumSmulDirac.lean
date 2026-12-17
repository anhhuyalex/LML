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
changed on a null set to get a Markov kernel. For points of a countable type, the weights are the
masses of the points, and weights with a finite sum can be normalized.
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

section Countable

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Nonempty ι] {P : Measure Ω} {w : ι → Ω → ℝ≥0∞}

/-- Measurable random weights on a countable type that have sum one almost surely are almost surely
the masses of the points under a Markov kernel. -/
theorem exists_isMarkovKernel_apply_singleton_eq (hw : ∀ i, Measurable (w i))
    (h1 : ∀ᵐ ω ∂P, ∑' i, w i ω = 1) :
    ∃ κ : Kernel Ω ι, IsMarkovKernel κ ∧ ∀ᵐ ω ∂P, ∀ i, κ ω {i} = w i ω := by
  obtain ⟨κ, hκ, h⟩ := exists_isMarkovKernel_sum_smul_dirac hw
    (x := fun i _ => i) (fun _ => measurable_const) h1
  exact ⟨κ, hκ, h.mono fun ω h i => by rw [h, Measure.sum_smul_dirac_singleton]⟩

/-- **Normalized random weights.** Measurable random weights on a countable type whose sum is almost
surely positive and finite can be normalized: the normalized weights are almost surely the masses of
the points under a Markov kernel. -/
theorem exists_isMarkovKernel_apply_singleton_eq_div_tsum (hw : ∀ i, Measurable (w i))
    (h0 : ∀ᵐ ω ∂P, (∃ i, w i ω ≠ 0) ∧ ∑' i, w i ω < ∞) :
    ∃ κ : Kernel Ω ι, IsMarkovKernel κ ∧ ∀ᵐ ω ∂P, ∀ i, κ ω {i} = w i ω / ∑' j, w j ω :=
  exists_isMarkovKernel_apply_singleton_eq (fun i => (hw i).div (.tsum hw)) (h0.mono fun ω h => by
    obtain ⟨⟨i, hi⟩, hlt⟩ := h
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel (fun h0 => hi (tsum_eq_zero_iff.1 h0 i)) hlt.ne)

end Countable

end ProbabilityTheory
