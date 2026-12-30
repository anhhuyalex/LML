/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Filter

/-!
# Replacement of the points of a null set

Let a property hold at almost every point. There is a measurable map of the space to itself which
moves only the points of a null set, and whose values all have the property. So a function `f` that
satisfies a condition at almost every point can be replaced by `f ∘ τ`, which satisfies it at every
point, and which is still jointly measurable if `f` depends on another variable.

## Main results

* `MeasureTheory.exists_measurable_forall_and_ae_eq_id`: the map.
-/

public section

namespace MeasureTheory

/-- **Replacement of the points of a null set.** If `p x` holds for almost every `x`, and the
measure is not zero, then there is a measurable map `τ` with `τ x = x` for almost every `x`, such
that `p (τ x)` holds for every `x`. The set of the `x` with `p x` need not be measurable. -/
theorem exists_measurable_forall_and_ae_eq_id {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ τ : α → α, Measurable τ ∧ (∀ x, p (τ x)) ∧ ∀ᵐ x ∂μ, τ x = x := by
  classical
  obtain ⟨s, hs, hsm, hs0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hsp (x : α) (hx : x ∉ s) : p x := not_not.1 fun h' => hx (hs h')
  have hsc : ∀ᵐ x ∂μ, x ∉ s := measure_eq_zero_iff_ae_notMem.1 hs0
  obtain ⟨x₀, hx₀⟩ := hsc.exists
  refine ⟨fun x => if x ∈ s then x₀ else x, .ite hsm measurable_const measurable_id, fun x => ?_,
    hsc.mono fun x hx => by simp only [hx, ite_false]⟩
  by_cases hx : x ∈ s
  · simpa only [hx, ite_true] using hsp x₀ hx₀
  · simpa only [hx, ite_false] using hsp x hx

end MeasureTheory
