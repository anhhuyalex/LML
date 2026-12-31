/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Finset.Powerset
import LeanMachineLearning.ForMathlib.Combinatorics.DownCompression
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compressions do not increase influences

Let `𝒜` be a family of subsets of a finite set `u`. An element `i` is pivotal for `𝒜` at `s` if
exactly one of `insert i s` and `s.erase i` belongs to `𝒜`. The number of the subsets of `u` at
which `i` is pivotal, divided by `2 ^ #u`, is the influence of `i`. Down-compressions along any
element do not increase any influence. So every family can be replaced by a lower set with as many
members and with influences which are not larger.

## Main results

* `Finset.card_filter_pivotal_compression_le`: one compression.
* `Finset.exists_isLowerSet_card_eq_forall_card_filter_pivotal_le`: the lower set.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 9.10.
-/

public section

open scoped FinsetFamily

namespace Finset

variable {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {u : Finset α}

/-- A compression along an element of `u` keeps a family of subsets of `u` a family of subsets
of `u`. -/
theorem compression_subset_powerset (h𝒜 : 𝒜 ⊆ u.powerset) (a : α) : 𝓓 a 𝒜 ⊆ u.powerset := by
  intro s hs
  rcases Down.mem_compression.1 hs with h | h
  · exact h𝒜 h.1
  · exact mem_powerset.2 ((subset_insert a s).trans (mem_powerset.1 (h𝒜 h.2)))

/-- **Compressions do not increase influences**: the number of the subsets of `u` at which `i` is
pivotal does not increase under a down-compression along any element. -/
theorem card_filter_pivotal_compression_le (h𝒜 : 𝒜 ⊆ u.powerset) (a i : α) :
    #{s ∈ u.powerset | ¬(insert i s ∈ 𝓓 a 𝒜 ↔ s.erase i ∈ 𝓓 a 𝒜)} ≤
      #{s ∈ u.powerset | ¬(insert i s ∈ 𝒜 ↔ s.erase i ∈ 𝒜)} := by
  by_cases ha : a ∈ u
  swap
  · have h : 𝓓 a 𝒜 = 𝒜 := Down.compression_eq_self_iff.2 fun s hs ↦ by
      rwa [erase_eq_of_notMem fun h ↦ ha (mem_powerset.1 (h𝒜 hs) h)]
    rw [h]
  obtain ⟨v, hav, rfl⟩ : ∃ v, a ∉ v ∧ insert a v = u :=
    ⟨u.erase a, notMem_erase a u, insert_erase ha⟩
  simp only [card_filter]
  rw [sum_powerset_insert hav, sum_powerset_insert hav, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun s hs ↦ ?_
  have has : a ∉ s := fun h ↦ hav (mem_powerset.1 hs h)
  rcases eq_or_ne i a with rfl | hia
  · have h1 : insert i (insert i s) = insert i s := insert_eq_of_mem (mem_insert_self i s)
    simp only [Down.mem_compression, h1, erase_insert has, erase_eq_of_notMem has]
    by_cases h : insert i s ∈ 𝒜 <;> by_cases h' : s ∈ 𝒜 <;> simp [h, h']
  · have h1 : insert i (insert a s) = insert a (insert i s) := insert_comm i a s
    have h2 : (insert a s).erase i = insert a (s.erase i) := erase_insert_of_ne hia.symm
    have h3 : a ∉ insert i s := by simp [has, hia.symm]
    have h4 : a ∉ s.erase i := fun h ↦ has (mem_of_mem_erase h)
    simp only [Down.mem_compression, h1, h2, erase_insert h3, erase_insert h4,
      erase_eq_of_notMem h3, erase_eq_of_notMem h4, insert_idem]
    by_cases k1 : insert a (insert i s) ∈ 𝒜 <;> by_cases k2 : insert i s ∈ 𝒜 <;>
      by_cases k3 : insert a (s.erase i) ∈ 𝒜 <;> by_cases k4 : s.erase i ∈ 𝒜 <;>
      simp [k1, k2, k3, k4]

/-- **Lower sets minimize the influences** (Boucheron, Lugosi and Massart, Theorem 9.10): for every
family of subsets of `u` there is a lower set with as many members such that every element is
pivotal at most as often as for the family. -/
theorem exists_isLowerSet_card_eq_forall_card_filter_pivotal_le (h𝒜 : 𝒜 ⊆ u.powerset) :
    ∃ ℬ ⊆ u.powerset, IsLowerSet (ℬ : Set (Finset α)) ∧ #ℬ = #𝒜 ∧
      ∀ i, #{s ∈ u.powerset | ¬(insert i s ∈ ℬ ↔ s.erase i ∈ ℬ)} ≤
        #{s ∈ u.powerset | ¬(insert i s ∈ 𝒜 ↔ s.erase i ∈ 𝒜)} := by
  obtain ⟨l, hl⟩ := Down.exists_isLowerSet_foldr_compression 𝒜
  have key (l : List α) : l.foldr Down.compression 𝒜 ⊆ u.powerset ∧
      #(l.foldr Down.compression 𝒜) = #𝒜 ∧
      ∀ i, #{s ∈ u.powerset | ¬(insert i s ∈ l.foldr Down.compression 𝒜 ↔
          s.erase i ∈ l.foldr Down.compression 𝒜)} ≤
        #{s ∈ u.powerset | ¬(insert i s ∈ 𝒜 ↔ s.erase i ∈ 𝒜)} := by
    induction l with
    | nil => exact ⟨h𝒜, rfl, fun _ ↦ le_rfl⟩
    | cons a l ih =>
      exact ⟨compression_subset_powerset ih.1 a, (Down.card_compression a _).trans ih.2.1,
        fun i ↦ (card_filter_pivotal_compression_le ih.1 a i).trans (ih.2.2 i)⟩
  exact ⟨_, (key l).1, hl, (key l).2⟩

end Finset
