/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support

/-!
# Closed relations between independent points hold on the diagonal

If a continuous function `f x y` lies in a closed set for almost every `x` and almost every `y`,
then `f x x` lies in it for almost every `x`.  For example, if `⟪x, y⟫ ≤ q` for almost all pairs,
then `‖x‖ ^ 2 ≤ q` almost everywhere.

## Main declarations

* `MeasureTheory.ae_apply_self_mem_of_ae_ae_mem`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace MeasureTheory

/-- Let `f` be continuous and `C` closed.  If `f x y ∈ C` for `ν`-almost every `x` and `ν`-almost
every `y`, then `f x x ∈ C` for `ν`-almost every `x`.  At a point `x` of the support with
`f x x ∉ C` there would be a neighbourhood `V` of `x`, of positive measure, with `f a b ∉ C` for all
`a, b ∈ V`. -/
theorem ae_apply_self_mem_of_ae_ae_mem {X Y : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] [TopologicalSpace Y] {ν : Measure X}
    {f : X → X → Y} (hf : Continuous (uncurry f)) {C : Set Y} (hC : IsClosed C)
    (h : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, f x y ∈ C) : ∀ᵐ x ∂ν, f x x ∈ C := by
  filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
  by_contra hxC
  have hU : uncurry f ⁻¹' Cᶜ ∈ 𝓝 (x, x) := (hC.isOpen_compl.preimage hf).mem_nhds hxC
  rw [nhds_prod_eq, mem_prod_same_iff] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  have hν : ν V ≠ 0 := (Measure.mem_support_iff_forall x |>.1 hx V hV).ne'
  obtain ⟨a, ha, haC⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hν (ae_restrict_of_ae h)
  obtain ⟨b, hb, hbC⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hν (ae_restrict_of_ae haC)
  exact hVU (mk_mem_prod ha hb) hbC

end MeasureTheory
