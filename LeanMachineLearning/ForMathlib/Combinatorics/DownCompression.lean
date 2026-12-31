/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compression of a family of sets to a lower set

The down-compression `𝓓 a 𝒜` of a family of finite sets removes the element `a` from each member
whenever the result is not yet in the family. It keeps the number of members
(`Down.card_compression`) and does not create shattered sets
(`Finset.shatterer_compress_subset_shatterer`). A family which no compression changes is a lower
set, and finitely many compressions lead to such a family, because each of them that changes the
family decreases the sum of the sizes of its members. A lower set shatters exactly its members
(`Finset.shatterer_eq`), so this gives a second proof that a family of `m` sets shatters at least
`m` sets (Mathlib's `Finset.card_le_card_shatterer`, which is proved there by induction).

## Main results

* `Down.isLowerSet_iff_forall_compression_eq`: the families which no compression changes.
* `Down.exists_isLowerSet_foldr_compression`: finitely many compressions give a lower set.
* `Finset.exists_isLowerSet_card_eq_shatterer_subset`: every family has a compressed form with as
  many members and no new shattered sets.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.8.
-/

public section

open Finset
open scoped FinsetFamily

variable {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)}

namespace Down

/-- A family is a lower set if and only if it contains `s.erase a` with each member `s`, for all
`a`. -/
private lemma isLowerSet_iff_forall_erase_mem :
    IsLowerSet (𝒜 : Set (Finset α)) ↔ ∀ a, ∀ s ∈ 𝒜, s.erase a ∈ 𝒜 := by
  refine ⟨fun h a s hs ↦ h (erase_subset a s) hs, fun h s t hts hs ↦ ?_⟩
  have key (u : Finset α) : s \ u ∈ 𝒜 := by
    induction u using Finset.induction_on with
    | empty => simpa using hs
    | insert a u _ ih => rw [sdiff_insert]; exact h a _ ih
  have := key (s \ t)
  rwa [Finset.sdiff_sdiff_eq_self hts] at this

/-- A compression does not change the family if and only if the family contains `s.erase a` with
each member `s`. -/
theorem compression_eq_self_iff {a : α} : 𝓓 a 𝒜 = 𝒜 ↔ ∀ s ∈ 𝒜, s.erase a ∈ 𝒜 := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · have := erase_mem_compression hs (a := a)
    rwa [h] at this
  · ext s
    rw [mem_compression]
    refine ⟨?_, fun hs ↦ .inl ⟨hs, h s hs⟩⟩
    rintro (hs | ⟨hs, hins⟩)
    · exact hs.1
    · by_cases ha : a ∈ s
      · rwa [insert_eq_of_mem ha] at hins
      · simpa [erase_insert ha] using h _ hins

/-- **The families which no compression changes are the lower sets** (van Handel,
Problem 7.8(d)). -/
theorem isLowerSet_iff_forall_compression_eq :
    IsLowerSet (𝒜 : Set (Finset α)) ↔ ∀ a, 𝓓 a 𝒜 = 𝒜 := by
  simp only [isLowerSet_iff_forall_erase_mem, compression_eq_self_iff]

/-- A compression which changes the family decreases the sum of the sizes of the members. -/
theorem sum_card_compression_lt {a : α} (h : 𝓓 a 𝒜 ≠ 𝒜) : ∑ s ∈ 𝓓 a 𝒜, #s < ∑ s ∈ 𝒜, #s := by
  let R := {s ∈ 𝒜 | s.erase a ∉ 𝒜}
  have ha {s : Finset α} (hs : s ∈ R) : a ∈ s := by
    by_contra ha
    exact (mem_filter.1 hs).2 ((erase_eq_of_notMem ha).symm ▸ (mem_filter.1 hs).1)
  have hR : R.Nonempty := by
    rw [ne_eq, compression_eq_self_iff] at h
    push Not at h
    exact h.imp fun s hs ↦ mem_filter.2 hs
  have heq : 𝓓 a 𝒜 = {s ∈ 𝒜 | s.erase a ∈ 𝒜} ∪ R.image (·.erase a) := by
    ext s
    simp only [mem_compression, mem_union, mem_filter, mem_image]
    refine or_congr_right ⟨fun hs ↦ ?_, ?_⟩
    · have has : a ∉ s := fun has ↦ hs.1 (insert_eq_of_mem has ▸ hs.2)
      exact ⟨insert a s, mem_filter.2 ⟨hs.2, by rw [erase_insert has]; exact hs.1⟩,
        erase_insert has⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(mem_filter.1 hu).2, by rw [insert_erase (ha hu)]; exact (mem_filter.1 hu).1⟩
  calc ∑ s ∈ 𝓓 a 𝒜, #s ≤ ∑ s ∈ 𝒜 with s.erase a ∈ 𝒜, #s + ∑ s ∈ R, #(s.erase a) := by
        rw [heq]
        refine ((Nat.le_add_right _ _).trans_eq sum_union_inter).trans (Nat.add_le_add_left ?_ _)
        exact sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
    _ < ∑ s ∈ 𝒜 with s.erase a ∈ 𝒜, #s + ∑ s ∈ R, #s :=
        Nat.add_lt_add_left (sum_lt_sum_of_nonempty hR fun s hs ↦ card_erase_lt_of_mem (ha hs)) _
    _ = ∑ s ∈ 𝒜, #s := sum_filter_add_sum_filter_not _ _ _

/-- **Finitely many compressions give a lower set** (van Handel, Problem 7.8(e)). -/
theorem exists_isLowerSet_foldr_compression (𝒜 : Finset (Finset α)) :
    ∃ l : List α, IsLowerSet ((l.foldr compression 𝒜 : Finset (Finset α)) : Set (Finset α)) := by
  induction h : ∑ s ∈ 𝒜, #s using Nat.strong_induction_on generalizing 𝒜 with
  | _ n ih =>
    by_cases hall : ∀ a, 𝓓 a 𝒜 = 𝒜
    · exact ⟨[], isLowerSet_iff_forall_compression_eq.2 hall⟩
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    obtain ⟨l, hl⟩ := ih _ (h ▸ sum_card_compression_lt ha) _ rfl
    exact ⟨l ++ [a], by simpa using hl⟩

end Down

/-- **The compressed form of a family** (van Handel, Problem 7.8): for every family of finite sets
there is a lower set with as many members which shatters no other sets than the family. With
`Finset.shatterer_eq` this gives `#𝒜 ≤ #𝒜.shatterer` (Pajor), Theorem 7.19 of the notes. -/
theorem Finset.exists_isLowerSet_card_eq_shatterer_subset (𝒜 : Finset (Finset α)) :
    ∃ ℬ : Finset (Finset α), IsLowerSet (ℬ : Set (Finset α)) ∧ #ℬ = #𝒜 ∧
      ℬ ⊆ 𝒜.shatterer := by
  obtain ⟨l, hl⟩ := Down.exists_isLowerSet_foldr_compression 𝒜
  refine ⟨_, hl, ?_, (shatterer_eq.2 hl).symm.subset.trans ?_⟩
  · clear hl
    induction l with
    | nil => rfl
    | cons a l ih => exact (Down.card_compression a _).trans ih
  · clear hl
    induction l with
    | nil => exact Subset.rfl
    | cons a l ih => exact (shatterer_compress_subset_shatterer a _).trans ih
