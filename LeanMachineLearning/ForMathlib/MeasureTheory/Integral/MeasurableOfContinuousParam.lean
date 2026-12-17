/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Measurability of an integral that depends on a continuous parameter

Let `f : α → X → E` be dominated by an integrable function and continuous in the parameter `x`.
If `f · x` is almost everywhere strongly measurable for every `x`, then `x ↦ ∫ a, f a x ∂μ` is
continuous.  Without this measurability the integral can be discontinuous, because the Bochner
integral of a nonmeasurable function is zero by convention.  It is still a measurable function
of `x`: the set of good parameters is closed, the integral is continuous on it, and it vanishes
on the complement.

## Main results

* `MeasureTheory.isClosed_setOf_aestronglyMeasurable`: the set of good parameters is closed.
* `MeasureTheory.measurable_integral_of_continuous_of_dominated`: measurability in the parameter.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {α X E : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace X]
  [FirstCountableTopology X]

/-- If `f a` is continuous for almost every `a`, the parameters `x` for which `f · x` is almost
everywhere strongly measurable form a closed set. -/
theorem isClosed_setOf_aestronglyMeasurable [TopologicalSpace E] [PseudoMetrizableSpace E]
    {f : α → X → E} (hf : ∀ᵐ a ∂μ, Continuous (f a)) :
    IsClosed {x | AEStronglyMeasurable (f · x) μ} := by
  refine IsSeqClosed.isClosed fun x y hx hxy => ?_
  exact aestronglyMeasurable_of_tendsto_ae atTop hx
    (hf.mono fun a ha => (ha.tendsto y).comp hxy)

/-- If `f a` is continuous for almost every `a` and `f` is dominated by an integrable function,
then `x ↦ ∫ a, f a x ∂μ` is measurable.  No measurability of `f` in `a` is assumed. -/
theorem measurable_integral_of_continuous_of_dominated [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {f : α → X → E} {bound : α → ℝ} (hf : ∀ᵐ a ∂μ, Continuous (f a))
    (hb : ∀ x, ∀ᵐ a ∂μ, ‖f a x‖ ≤ bound a) (hbound : Integrable bound μ) :
    Measurable fun x => ∫ a, f a x ∂μ := by
  classical
  set A := {x | AEStronglyMeasurable (f · x) μ}
  have hcont : ContinuousOn (fun x => ∫ a, f a x ∂μ) A :=
    continuousOn_of_dominated (fun _ hx => hx) (fun x _ => hb x) hbound
      (hf.mono fun _ ha => ha.continuousOn)
  have heq : (fun x => ∫ a, f a x ∂μ) = A.piecewise (fun x => ∫ a, f a x ∂μ) fun _ => 0 := by
    funext x
    by_cases hx : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx, integral_non_aestronglyMeasurable hx]
  rw [heq]
  exact hcont.measurable_piecewise continuousOn_const
    (isClosed_setOf_aestronglyMeasurable hf).measurableSet

end MeasureTheory
