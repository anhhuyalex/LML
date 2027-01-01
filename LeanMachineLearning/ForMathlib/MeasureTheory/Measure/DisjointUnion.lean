/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The measure on a disjoint union

For measures `μ` on `α` and `ν` on `β`, the measure `μ.map Sum.inl + ν.map Sum.inr` on `α ⊕ β` is
`μ` on `α` and `ν` on `β`. Integrals for it are sums of two integrals.

## Main results

* `MeasureTheory.integrable_map_inl_add_map_inr_iff`, `MeasureTheory.integral_map_inl_add_map_inr`:
  integrability and the integral.
* `MeasureTheory.sigmaFinite_map_inl_add_map_inr`: the measure is σ-finite.
* `MeasureTheory.withDensity_map_inl_add_map_inr`: measures with a density.
-/

public section

open Set

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] {f : α ⊕ β → E}

theorem integrable_map_inl_add_map_inr_iff :
    Integrable f (μ.map Sum.inl + ν.map Sum.inr) ↔
      Integrable (fun x => f (.inl x)) μ ∧ Integrable (fun y => f (.inr y)) ν := by
  rw [integrable_add_measure, MeasurableEmbedding.inl.integrable_map_iff,
    MeasurableEmbedding.inr.integrable_map_iff]
  rfl

theorem integral_map_inl_add_map_inr [NormedSpace ℝ E] (h₁ : Integrable (fun x => f (.inl x)) μ)
    (h₂ : Integrable (fun y => f (.inr y)) ν) :
    ∫ z, f z ∂(μ.map Sum.inl + ν.map Sum.inr) = ∫ x, f (.inl x) ∂μ + ∫ y, f (.inr y) ∂ν := by
  obtain ⟨h₁', h₂'⟩ := integrable_add_measure.1 (integrable_map_inl_add_map_inr_iff.2 ⟨h₁, h₂⟩)
  rw [integral_add_measure h₁' h₂', MeasurableEmbedding.inl.integral_map,
    MeasurableEmbedding.inr.integral_map]

instance sigmaFinite_map_inl_add_map_inr [SigmaFinite μ] [SigmaFinite ν] :
    SigmaFinite (μ.map Sum.inl + ν.map Sum.inr) := by
  have := MeasurableEmbedding.inl (β := β) |>.sigmaFinite_map (μ := μ)
  have := MeasurableEmbedding.inr (α := α) |>.sigmaFinite_map (μ := ν)
  infer_instance

/-- A density with respect to the sum of two measures on a disjoint union is a pair of densities. -/
theorem withDensity_map_inl_add_map_inr (g : α ⊕ β → ENNReal) :
    (μ.map Sum.inl + ν.map Sum.inr).withDensity g =
      (μ.withDensity fun x => g (.inl x)).map Sum.inl +
        (ν.withDensity fun y => g (.inr y)).map Sum.inr := by
  rw [withDensity_add_measure]
  exact congrArg₂ (· + ·) (MeasurableEmbedding.inl.map_withDensity_comp g).symm
    (MeasurableEmbedding.inr.map_withDensity_comp g).symm

end MeasureTheory
