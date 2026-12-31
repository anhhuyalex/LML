/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Weak transport costs

A coupling of `μ` and `ν` with first marginal `μ` is a Markov kernel `κ` with `κ ∘ₘ μ = ν`. In a
*weak transport cost* the price of moving the mass at `x` depends on the whole law `κ x` of its
destination:
`weakTransportCost C μ ν = inf ∫⁻ x, C x (κ x) ∂μ`.
The cost `C x ρ = ∫⁻ y, c (x, y) ∂ρ` is the usual transport cost, and `C x ρ = ρ {y | y ≠ x} ^ 2`
gives Marton's asymmetric distance.

## Main results

* `ProbabilityTheory.weakTransportCost`: the weak transport cost.
* `ProbabilityTheory.weakTransportCost_map_le`: invariance under measurable equivalences.

## References

* R. van Handel, *Probability in High Dimension*, Proposition 4.27.
* N. Gozlan, C. Roberto, P.-M. Samson and P. Tetali, *Kantorovich duality for general transport
  costs and applications*, J. Funct. Anal. 273 (2017).
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace ProbabilityTheory

section Basic

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X']
  [MeasurableSpace Y']

/-- The **weak transport cost** from `μ` to `ν`: the infimum of `∫⁻ x, C x (κ x) ∂μ` over the Markov
kernels `κ` which send `μ` to `ν`. The cost `C x ρ` of spreading a unit mass at `x` according to `ρ`
need not be linear in `ρ`. -/
noncomputable def weakTransportCost (C : X → Measure Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    ℝ≥0∞ :=
  ⨅ (κ : Kernel X Y) (_ : IsMarkovKernel κ) (_ : κ ∘ₘ μ = ν), ∫⁻ x, C x (κ x) ∂μ

/-- The weak transport cost as an infimum over Markov kernels. -/
theorem weakTransportCost_def (C : X → Measure Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    weakTransportCost C μ ν = ⨅ (κ : Kernel X Y) (_ : IsMarkovKernel κ) (_ : κ ∘ₘ μ = ν),
      ∫⁻ x, C x (κ x) ∂μ :=
  (rfl)

/-- Every Markov kernel from `μ` to `ν` bounds the weak transport cost. -/
theorem weakTransportCost_le {C : X → Measure Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
    (κ : Kernel X Y) [hκ : IsMarkovKernel κ] (h : κ ∘ₘ μ = ν) :
    weakTransportCost C μ ν ≤ ∫⁻ x, C x (κ x) ∂μ :=
  iInf₂_le_of_le κ hκ (iInf_le _ h)

/-- A weak transport cost below `b` is realized by a kernel of cost below `b`. -/
theorem weakTransportCost_lt_iff {C : X → Measure Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
    {b : ℝ≥0∞} : weakTransportCost C μ ν < b ↔
      ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧ ∫⁻ x, C x (κ x) ∂μ < b := by
  simp only [weakTransportCost, iInf_lt_iff, exists_prop]

/-- Weak transport costs along measurable equivalences. -/
theorem weakTransportCost_map_le (C : X' → Measure Y' → ℝ≥0∞) (e : X ≃ᵐ X') (f : Y ≃ᵐ Y')
    (μ : Measure X) (ν : Measure Y) :
    weakTransportCost C (μ.map e) (ν.map f) ≤
      weakTransportCost (fun x ρ => C (e x) (ρ.map f)) μ ν := by
  refine le_iInf₂ fun κ hκ => le_iInf fun h => ?_
  have hκ' : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map _ f.measurable
  refine (weakTransportCost_le ((κ.map f).comap e.symm e.symm.measurable) ?_).trans_eq ?_
  · refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable, lintegral_map_equiv,
      lintegral_map_equiv, ← h]
    rw [Measure.lintegral_bind (f := fun y => g (f y)) (Kernel.aemeasurable _)
      (hg.comp f.measurable).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply, e.symm_apply_apply, Kernel.map_apply _ f.measurable,
      lintegral_map_equiv]
  · rw [lintegral_map_equiv]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply, e.symm_apply_apply, Kernel.map_apply _ f.measurable]

/-- A cost which is measurable on probability measures can be evaluated along a Markov kernel. -/
theorem measurable_cost_kernel {W : Type*} [MeasurableSpace W] {C : X → Measure Y → ℝ≥0∞}
    (hC : Measurable fun q : X × ProbabilityMeasure Y => C q.1 q.2.toMeasure) {f : W → X}
    (hf : Measurable f) (κ : Kernel W Y) [IsMarkovKernel κ] :
    Measurable fun w => C (f w) (κ w) :=
  hC.comp (f := fun w => (f w, (⟨κ w, inferInstance⟩ : ProbabilityMeasure Y)))
    (hf.prodMk κ.measurable.subtype_mk)

end Basic

end ProbabilityTheory

end
