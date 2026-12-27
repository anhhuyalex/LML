/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.IsLUB

/-!
# A countable subfamily with the same suprema

Countably many bounded functions on the same type attain their suprema on a countable set, in a
first countable order topology. This reduces suprema over an arbitrary class to countable ones,
for instance the finitely many signed sums of a class of functions on a sample.

## Main results

* `exists_countable_forall_ciSup_eq`: the common countable set.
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
