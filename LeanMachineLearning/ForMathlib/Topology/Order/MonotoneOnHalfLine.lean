/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Monotone functions on a closed half-line

A function that is monotone on `(a, ∞)` and continuous from the right at `a` is monotone on
`[a, ∞)`.

## Main results

* `MonotoneOn.Ici_of_Ioi`, `AntitoneOn.Ici_of_Ioi`: the two forms.
-/

public section

open Set Filter Topology

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
  [TopologicalSpace β] [Preorder β] {f : α → β} {a : α}

/-- A function that is nonincreasing on `(a, ∞)` and continuous from the right at `a` is
nonincreasing on `[a, ∞)`. -/
theorem AntitoneOn.Ici_of_Ioi [ClosedIciTopology β] (h : AntitoneOn f (Ioi a))
    (hc : ContinuousWithinAt f (Ioi a) a) : AntitoneOn f (Ici a) := by
  intro x hx y hy hxy
  obtain rfl | hxa := (mem_Ici.1 hx).eq_or_lt
  · obtain rfl | hya := hxy.eq_or_lt
    · exact le_rfl
    · have := nhdsGT_neBot_of_exists_gt ⟨y, hya⟩
      refine ge_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsGT hya] with z hz using h hz.1 hya hz.2.le
  · exact h hxa (hxa.trans_le hxy) hxy

/-- A function that is nondecreasing on `(a, ∞)` and continuous from the right at `a` is
nondecreasing on `[a, ∞)`. -/
theorem MonotoneOn.Ici_of_Ioi [ClosedIicTopology β] (h : MonotoneOn f (Ioi a))
    (hc : ContinuousWithinAt f (Ioi a) a) : MonotoneOn f (Ici a) :=
  (AntitoneOn.Ici_of_Ioi (β := βᵒᵈ) h.dual_right hc).dual_right
