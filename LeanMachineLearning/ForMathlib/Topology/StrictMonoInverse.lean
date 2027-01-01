/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous inverses of strictly increasing functions on a segment

* `StrictMonoOn.exists_continuous_rightInverse_Icc`: a continuous strictly increasing function on
  `[a, b]` has a globally continuous right inverse on `[f a, f b]` with values in `[a, b]`.
-/

public section

open Set

/-- A function that is continuous and strictly increasing on `[a, b]` has a continuous right
inverse: there is a continuous `g` with values in `[a, b]` and `f (g y) = y` for
`y ∈ [f a, f b]`. -/
theorem StrictMonoOn.exists_continuous_rightInverse_Icc {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {f : α → β} {a b : α}
    (hf : StrictMonoOn f (Icc a b)) (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) :
    ∃ g : β → α, Continuous g ∧ (∀ y, g y ∈ Icc a b) ∧ ∀ y ∈ Icc (f a) (f b), f (g y) = y := by
  have hfab : f a ≤ f b := hf.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have himage : f '' Icc a b = Icc (f a) (f b) :=
    hc.image_Icc_of_monotoneOn hab hf.monotoneOn
  let e : Icc a b ≃o Icc (f a) (f b) := (hf.orderIso f _).trans (Set.orderIsoOfEq _ _ himage)
  refine ⟨fun y => (e.symm (projIcc (f a) (f b) hfab y)).val,
    continuous_subtypeVal.comp (e.symm.continuous.comp continuous_projIcc),
    fun y => Subtype.property _, fun y hy => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply (projIcc (f a) (f b) hfab y))
  rw [projIcc_of_mem hfab hy] at h
  change f (e.symm (projIcc (f a) (f b) hfab y)).val = y
  rw [projIcc_of_mem hfab hy]
  exact h
