/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Constructions

/-!
# Almost everywhere convergence in a countable product

A family of functions with values in a countable product of topological spaces converges almost
everywhere along a filter if and only if each coordinate does.
-/

public section

open Filter Topology

namespace MeasureTheory

/-- **Almost everywhere convergence in a countable product is coordinatewise.** The filter is
arbitrary, the coordinate spaces are arbitrary topological spaces, and the limit may depend on the
point. Applied twice, it gives the entrywise criterion for matrices. -/
theorem ae_tendsto_pi_iff {Ω A ι : Type*} {X : ι → Type*} [Countable ι]
    [∀ i, TopologicalSpace (X i)] {F : Type*} [FunLike F (Set Ω) ENNReal] [OuterMeasureClass F Ω]
    {μ : F} {l : Filter A} {f : A → Ω → ∀ i, X i} {g : Ω → ∀ i, X i} :
    (∀ᵐ ω ∂μ, Tendsto (fun a ↦ f a ω) l (𝓝 (g ω))) ↔
      ∀ i, ∀ᵐ ω ∂μ, Tendsto (fun a ↦ f a ω i) l (𝓝 (g ω i)) := by
  simp only [tendsto_pi_nhds, ae_all_iff]

end MeasureTheory
