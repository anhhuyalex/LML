/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.IsLUB
import TauCeti.Topology.Order.LeftRight

/-!
# A countable subfamily with the same suprema

Countably many bounded functions on the same type attain their suprema on a countable set, in a
first countable order topology. This reduces suprema over an arbitrary class to countable ones,
for instance the finitely many signed sums of a class of functions on a sample.

## Main results

* `exists_countable_forall_ciSup_eq`: the common countable set for countably many functions.
* `exists_countable_forall_ciSup_eq_of_continuousWithinAt_Ioi`: the common countable set for all
  right-continuous functions on a linear order.
-/

public section

open Filter Set Topology

/-- For countably many functions `g k`, each bounded above, there is a countable nonempty set `s`
of indices over which every `g k` has the same supremum as over all indices. -/
theorem exists_countable_forall_ciSup_eq {α κ T : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [FirstCountableTopology α] [Countable κ] [Nonempty T]
    (g : κ → T → α) (hg : ∀ k, BddAbove (range (g k))) :
    ∃ s : Set T, s.Countable ∧ s.Nonempty ∧ ∀ k, ⨆ t : s, g k t = ⨆ t, g k t := by
  have h (k : κ) : ∃ t : ℕ → T, Tendsto (fun n => g k (t n)) atTop (𝓝 (⨆ t, g k t)) := by
    obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sSup (range_nonempty (g k)) (hg k)
    choose t ht using hmem
    exact ⟨t, by simpa only [ht, sSup_range] using hu⟩
  choose t ht using h
  set s : Set T := insert (Classical.arbitrary T) (range fun p : κ × ℕ => t p.1 p.2) with hs
  have : Nonempty s := ⟨⟨_, mem_insert _ _⟩⟩
  refine ⟨s, (countable_range _).insert _, insert_nonempty _ _, fun k => ?_⟩
  have hbdd : BddAbove (range fun x : s => g k x) :=
    (hg k).mono (range_subset_iff.2 fun x => mem_range_self x.val)
  refine le_antisymm (ciSup_le fun x => le_ciSup (hg k) x.val) (le_of_tendsto' (ht k) fun n => ?_)
  exact le_ciSup hbdd ⟨t k n, mem_insert_of_mem _ ⟨(k, n), rfl⟩⟩

/-- In a second-countable linear order there is one countable set `s` such that every
right-continuous function that is bounded above has the same supremum over `s` as over all points.
This is the form for conditionally complete orders of
`TopologicalSpace.exists_countable_forall_isOpen_biSup_inter_eq`. -/
theorem exists_countable_forall_ciSup_eq_of_continuousWithinAt_Ioi (ι α : Type*) [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [ClosedIicTopology α] :
    ∃ s : Set ι, s.Countable ∧ ∀ g : ι → α, (∀ t, ContinuousWithinAt g (Ioi t) t) →
      BddAbove (range g) → ⨆ t : s, g t = ⨆ t, g t := by
  obtain ⟨s, hsc, hs, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  refine ⟨s, hsc, fun g hg hb => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iSup_of_empty', iSup_of_empty']
  have : Nonempty s := hs.nonempty.to_subtype
  have hbs : BddAbove (range fun t : s => g t) := hb.mono (range_comp_subset_range _ g)
  refine le_antisymm (ciSup_le fun t => le_ciSup hb t.val) (ciSup_le fun t => ?_)
  by_contra! h
  obtain ⟨x, hx, -, hlt⟩ := hs.exists_mem_Ici_apply_mem (hiso t) (hg t) (Ioi_mem_nhds h)
  exact (le_ciSup hbs ⟨x, hx⟩).not_gt hlt
