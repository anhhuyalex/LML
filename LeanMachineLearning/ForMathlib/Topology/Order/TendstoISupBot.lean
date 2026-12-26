/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.Basic

/-!
# Families whose supremum tends to the bottom element

If `⨆ k, f i k` tends to `⊥`, then so does `f i (k i)` for every selection `k`, also along a
sequence of indices `g`. For `f` with values in `ℝ≥0∞` this passes from a limit that is uniform in a
parameter to the limit for one value of the parameter.
-/

public section

open Filter Topology

/-- **A selection from a family whose supremum tends to `⊥`.** The type of the parameter `k` can
depend on the index `i`, and the selection is needed only along `g`. -/
theorem Filter.Tendsto.apply_of_iSup_bot {α ι ι' : Type*} [CompleteLattice α] [TopologicalSpace α]
    [OrderTopology α] {κ : ι → Sort*} {f : ∀ i, κ i → α} {l : Filter ι} {l' : Filter ι'}
    {g : ι' → ι} (h : Tendsto (fun i => ⨆ k, f i k) l (𝓝 ⊥)) (hg : Tendsto g l' l)
    (k : ∀ i, κ (g i)) :
    Tendsto (fun i => f (g i) (k i)) l' (𝓝 ⊥) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp hg) (fun _ => bot_le)
    fun i => le_iSup (f (g i)) (k i)

end
