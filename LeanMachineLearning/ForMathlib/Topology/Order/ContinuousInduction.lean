/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous induction with a threshold

To bound a continuous quantity `d` on `[a, b]`, it is often enough to bound it under the additional
assumption that it has not yet exceeded a larger threshold `r`. This is the bootstrap argument for
differential equations: the estimates that give the bound `C < r` hold only while the solution stays
in a region described by `r`.

## Main results

* `le_of_forall_bootstrap`: if `d ≤ r` on `[a, s]` implies `d s ≤ C` for every `s ∈ [a, b]`, where
  `C < r`, then `d ≤ C` on `[a, b]`.
-/

public section

open Set Filter
open scoped Topology

/-- **Continuous induction with a threshold.** Let `d` be continuous on `[a, b]` with `d a ≤ r`, and
let `C < r`. Suppose that for every `s ∈ [a, b]`, the bound `d ≤ r` on `[a, s]` implies the better
bound `d s ≤ C`. Then `d ≤ C` on `[a, b]`. -/
theorem le_of_forall_bootstrap {α β : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] {d : α → β} {r C : β} {a b : α} (hd : ContinuousOn d (Icc a b))
    (hCr : C < r) (hab : a ≤ b) (h0 : d a ≤ r)
    (hstep : ∀ s ∈ Icc a b, (∀ t ∈ Icc a s, d t ≤ r) → d s ≤ C) :
    ∀ t ∈ Icc a b, d t ≤ C := by
  have ha : d a ≤ C := hstep a ⟨le_rfl, hab⟩ fun t ht => by rwa [le_antisymm ht.2 ht.1]
  have hclosed : IsClosed ({t | d t ≤ C} ∩ Icc a b) := by
    rw [inter_comm]
    exact hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha fun t ht hsub => ?_
  -- just after `t` the quantity is still below `r`, so the hypothesis applies
  have hlt : ∀ᶠ u in 𝓝[>] t, d u < r :=
    ((hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Ioc_mem_nhdsGT ht.2) fun u hu => ⟨ht.1.trans hu.1.le, hu.2⟩)).eventually_lt_const
      ((hsub ⟨ht.1, le_rfl⟩).trans_lt hCr)
  obtain ⟨u, hu, hur⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht.2).1 hlt
  filter_upwards [Ioo_mem_nhdsGT hu, Ioc_mem_nhdsGT ht.2] with s hs hsb
  refine hstep s ⟨ht.1.trans hsb.1.le, hsb.2⟩ fun v hv => ?_
  rcases le_or_gt v t with hvt | hvt
  · exact (hsub ⟨hv.1, hvt⟩).trans hCr.le
  · exact (hur ⟨hvt, hv.2.trans_lt hs.2⟩).le
