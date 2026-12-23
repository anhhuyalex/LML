/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Convergence of the integrals of a bounded continuous function of converging functions

If `f i → g` almost everywhere on a finite measure space, then `∫ D (f i x) → ∫ D (g x)` for every
bounded continuous function `D`.
-/

@[expose] public section

open Filter Topology
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

open MeasureTheory

/-- The integrals of a bounded continuous function of `f i` converge if `f i` converges almost
everywhere on a finite measure space. -/
theorem tendsto_integral_comp_of_ae_tendsto {ι α X E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.IsCountablyGenerated] (D : X →ᵇ E) {f : ι → α → X} {g : α → X}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, D (f i x) ∂μ) l (𝓝 (∫ x, D (g x) ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => ‖D‖)
    (hf.mono fun _ hi => D.continuous.comp_aestronglyMeasurable hi)
    (.of_forall fun _ => ae_of_all _ fun _ => D.norm_coe_le_norm _) (integrable_const _)
    (h.mono fun _ hx => (D.continuous.tendsto _).comp hx)

end BoundedContinuousFunction
