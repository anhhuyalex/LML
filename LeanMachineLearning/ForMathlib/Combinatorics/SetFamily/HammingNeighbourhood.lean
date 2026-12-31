/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.SymmDiff

/-!
# Hamming neighbourhoods of families of sets

Points of the hypercube over a finite set `s` are the subsets of `s`, and `#(t ∆ u)` is the Hamming
distance. The neighbourhood of a family `𝒜` is the family of the sets at distance at most one from
`𝒜`. This file describes how it splits by membership of one element. These are the tools for proofs
of vertex isoperimetric inequalities by induction on `s`.

## Main results

* `Finset.nonMemberSubfamily_filter_symmDiff_le_one` and
  `Finset.memberSubfamily_filter_symmDiff_le_one`: the two halves of the neighbourhood of a family.
* `Finset.filter_symmDiff_le_add_one`: larger distances by iteration.
* `Finset.union_filter_symmDiff_eq_one`: the neighbourhood is the family and its vertex boundary.
* `Finset.sum_eq_sum_subfamily`: a sum over a family splits by membership of an element.
-/

public section

open scoped symmDiff

namespace Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {𝒜 : Finset (Finset ι)} {a : ι}

/-- If `t` and `u` differ in at most one element, and `a` belongs to `u` only, then `u` is `t` with
`a` added. -/
theorem insert_eq_of_card_symmDiff_le_one {t u : Finset ι} (h : #(t ∆ u) ≤ 1) (ht : a ∉ t)
    (hu : a ∈ u) : insert a t = u := by
  have key {i : ι} (hi : i ∈ t ∆ u) : i = a :=
    card_le_one.1 h _ hi _ (mem_symmDiff.2 (.inr ⟨hu, ht⟩))
  ext i
  rcases eq_or_ne i a with rfl | hia
  · simp [hu]
  · have h1 : i ∉ t ∆ u := fun hi ↦ hia (key hi)
    rw [mem_symmDiff] at h1
    simp only [mem_insert, hia, false_or]
    tauto

/-- Both halves of a family of subsets of `insert a s` are families of subsets of `s`. -/
theorem nonMemberSubfamily_subset_powerset (h𝒜 : 𝒜 ⊆ (insert a s).powerset) :
    𝒜.nonMemberSubfamily a ⊆ s.powerset := fun t ht ↦ by
  obtain ⟨ht, hat⟩ := mem_nonMemberSubfamily.1 ht
  exact mem_powerset.2 ((subset_insert_iff_of_notMem hat).1 (mem_powerset.1 (h𝒜 ht)))

/-- Both halves of a family of subsets of `insert a s` are families of subsets of `s`. -/
theorem memberSubfamily_subset_powerset (h𝒜 : 𝒜 ⊆ (insert a s).powerset) :
    𝒜.memberSubfamily a ⊆ s.powerset := fun t ht ↦ by
  obtain ⟨ht, hat⟩ := mem_memberSubfamily.1 ht
  exact mem_powerset.2 ((insert_subset_insert_iff hat).1 (mem_powerset.1 (h𝒜 ht)))

/-- The sets without `a` in the Hamming neighbourhood of a family: the neighbourhood of the half of
the family without `a`, and the other half. -/
theorem nonMemberSubfamily_filter_symmDiff_le_one (ha : a ∉ s) (h𝒜 : 𝒜 ⊆ (insert a s).powerset) :
    nonMemberSubfamily a {t ∈ (insert a s).powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1} =
      {t ∈ s.powerset | ∃ u ∈ 𝒜.nonMemberSubfamily a, #(t ∆ u) ≤ 1} ∪ 𝒜.memberSubfamily a := by
  ext t
  simp only [mem_nonMemberSubfamily, mem_union, mem_filter, mem_powerset, mem_memberSubfamily]
  constructor
  · rintro ⟨⟨hts, u, hu, htu⟩, hat⟩
    by_cases hau : a ∈ u
    · exact .inr ⟨insert_eq_of_card_symmDiff_le_one htu hat hau ▸ hu, hat⟩
    · exact .inl ⟨(subset_insert_iff_of_notMem hat).1 hts, u, ⟨hu, hau⟩, htu⟩
  · rintro (⟨hts, u, ⟨hu, -⟩, htu⟩ | ⟨ht, hat⟩)
    · exact ⟨⟨hts.trans (subset_insert a s), u, hu, htu⟩, fun h ↦ ha (hts h)⟩
    · refine ⟨⟨(subset_insert a t).trans (mem_powerset.1 (h𝒜 ht)), _, ht, ?_⟩, hat⟩
      rw [symmDiff_of_le (subset_insert a t), insert_sdiff_cancel hat, card_singleton]

/-- The sets with `a` in the Hamming neighbourhood of a family: the neighbourhood of the half of
the family with `a`, and the other half. -/
theorem memberSubfamily_filter_symmDiff_le_one (ha : a ∉ s) (h𝒜 : 𝒜 ⊆ (insert a s).powerset) :
    memberSubfamily a {t ∈ (insert a s).powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1} =
      {t ∈ s.powerset | ∃ u ∈ 𝒜.memberSubfamily a, #(t ∆ u) ≤ 1} ∪ 𝒜.nonMemberSubfamily a := by
  ext t
  simp only [mem_nonMemberSubfamily, mem_union, mem_filter, mem_powerset, mem_memberSubfamily]
  have hins {t u : Finset ι} (ht : a ∉ t) (hu : a ∉ u) : insert a t ∆ insert a u = t ∆ u := by
    ext i
    by_cases hi : i = a <;> simp [mem_symmDiff, hi, ht, hu]
  constructor
  · rintro ⟨⟨hts, u, hu, htu⟩, hat⟩
    by_cases hau : a ∈ u
    · refine .inl ⟨(insert_subset_insert_iff hat).1 hts, u.erase a, ⟨?_, notMem_erase a u⟩, ?_⟩
      · rwa [insert_erase hau]
      · rwa [← hins hat (notMem_erase a u), insert_erase hau]
    · rw [symmDiff_comm] at htu
      have h := insert_eq_of_card_symmDiff_le_one htu hau (mem_insert_self a t)
      have hut : u = t := by rw [← erase_insert hau, h, erase_insert hat]
      exact .inr ⟨hut ▸ hu, hat⟩
  · rintro (⟨hts, u, ⟨hu, hau⟩, htu⟩ | ⟨ht, hat⟩)
    · have hat : a ∉ t := fun h ↦ ha (hts h)
      exact ⟨⟨insert_subset_insert a hts, _, hu, by rwa [hins hat hau]⟩, hat⟩
    · refine ⟨⟨insert_subset (mem_insert_self a s) (mem_powerset.1 (h𝒜 ht)), t, ht, ?_⟩, hat⟩
      rw [symmDiff_comm, symmDiff_of_le (subset_insert a t), insert_sdiff_cancel hat,
        card_singleton]

/-- The sets at distance at most `r + 1` from a family are the neighbours of the sets at distance at
most `r`. -/
theorem filter_symmDiff_le_add_one (h𝒜 : 𝒜 ⊆ s.powerset) (r : ℕ) :
    ({t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ r + 1} : Finset (Finset ι)) =
      {t ∈ s.powerset | ∃ v ∈ ({t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ r} : Finset (Finset ι)),
        #(t ∆ v) ≤ 1} := by
  ext t
  simp only [mem_filter, and_congr_right_iff]
  refine fun hts ↦ ⟨fun ⟨u, hu, htu⟩ ↦ ?_, fun ⟨v, ⟨_, u, hu, hvu⟩, htv⟩ ↦ ⟨u, hu, ?_⟩⟩
  · rcases htu.lt_or_eq with h | h
    · exact ⟨t, ⟨hts, u, hu, Nat.le_of_lt_succ h⟩, by simp⟩
    obtain ⟨a, ha⟩ : (t ∆ u).Nonempty := card_pos.1 (by omega)
    have has : a ∈ s := (mem_symmDiff.1 ha).elim (fun h ↦ mem_powerset.1 hts h.1)
      fun h ↦ mem_powerset.1 (h𝒜 hu) h.1
    refine ⟨t ∆ {a}, ⟨mem_powerset.2 (symmDiff_subset_union.trans
      (union_subset (mem_powerset.1 hts) (singleton_subset_iff.2 has))), u, hu, ?_⟩, by simp⟩
    rw [symmDiff_right_comm, symmDiff_of_ge (singleton_subset_iff.2 ha),
      card_sdiff_of_subset (singleton_subset_iff.2 ha), card_singleton]
    omega
  · have := (card_le_card (symmDiff_triangle t v u)).trans (card_union_le _ _)
    omega

/-- The Hamming neighbourhood of a family is the family together with its vertex boundary. -/
theorem union_filter_symmDiff_eq_one (h𝒜 : 𝒜 ⊆ s.powerset) :
    𝒜 ∪ {t ∈ s.powerset \ 𝒜 | ∃ u ∈ 𝒜, #(t ∆ u) = 1} =
      ({t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1} : Finset (Finset ι)) := by
  ext t
  simp only [mem_union, mem_filter, mem_sdiff]
  constructor
  · rintro (ht | ⟨⟨hts, -⟩, u, hu, htu⟩)
    · exact ⟨h𝒜 ht, t, ht, by simp⟩
    · exact ⟨hts, u, hu, htu.le⟩
  · rintro ⟨hts, u, hu, htu⟩
    by_cases h𝒜t : t ∈ 𝒜
    · exact .inl h𝒜t
    · refine .inr ⟨⟨hts, h𝒜t⟩, u, hu, htu.antisymm (card_pos.2 (ne_empty_iff_nonempty.1 fun h0 ↦
        h𝒜t (by rwa [symmDiff_eq_bot.1 (show t ∆ u = ⊥ from h0)])))⟩

/-- A sum over a family splits by membership of `a`. -/
theorem sum_eq_sum_subfamily {M : Type*} [AddCommMonoid M] (a : ι) (𝒜 : Finset (Finset ι))
    (g : Finset ι → M) : ∑ t ∈ 𝒜, g t =
      ∑ t ∈ 𝒜.nonMemberSubfamily a, g t + ∑ t ∈ 𝒜.memberSubfamily a, g (insert a t) := by
  rw [← sum_filter_not_add_sum_filter 𝒜 (a ∈ ·)]
  congr 1
  refine (sum_nbij' (insert a) (erase · a) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) fun t _ ↦ rfl).symm
  · exact mem_filter.2 ⟨(mem_memberSubfamily.1 ht).1, mem_insert_self a t⟩
  · obtain ⟨ht, hat⟩ := mem_filter.1 ht
    exact mem_memberSubfamily.2 ⟨by rwa [insert_erase hat], notMem_erase a t⟩
  · exact erase_insert (mem_memberSubfamily.1 ht).2
  · exact insert_erase (mem_filter.1 ht).2

/-- There is a family with any two given halves. -/
theorem exists_nonMemberSubfamily_eq_memberSubfamily_eq (ha : a ∉ s) {ℐ 𝒥 : Finset (Finset ι)}
    (hℐ : ℐ ⊆ s.powerset) (h𝒥 : 𝒥 ⊆ s.powerset) :
    ∃ 𝒞 ⊆ (insert a s).powerset, 𝒞.nonMemberSubfamily a = ℐ ∧ 𝒞.memberSubfamily a = 𝒥 := by
  have hns {t : Finset ι} (ht : t ∈ s.powerset) : a ∉ t := fun h ↦ ha (mem_powerset.1 ht h)
  refine ⟨ℐ ∪ 𝒥.image (insert a), union_subset (fun t ht ↦ mem_powerset.2
    ((mem_powerset.1 (hℐ ht)).trans (subset_insert a s))) (image_subset_iff.2 fun t ht ↦
      mem_powerset.2 (insert_subset_insert a (mem_powerset.1 (h𝒥 ht)))), ?_, ?_⟩
  · ext t
    simp only [mem_nonMemberSubfamily, mem_union, mem_image]
    refine ⟨?_, fun h ↦ ⟨.inl h, hns (hℐ h)⟩⟩
    rintro ⟨h | ⟨u, -, rfl⟩, h'⟩
    · exact h
    · exact absurd (mem_insert_self a u) h'
  · ext t
    simp only [mem_memberSubfamily, mem_union, mem_image]
    refine ⟨?_, fun h ↦ ⟨.inr ⟨t, h, rfl⟩, hns (h𝒥 h)⟩⟩
    rintro ⟨h | ⟨u, hu, hut⟩, h'⟩
    · exact absurd (mem_insert_self a t) (hns (hℐ h))
    · rwa [← erase_insert h', ← hut, erase_insert (hns (h𝒥 hu))]

/-- Two sets at Hamming distance at most one are equal, or one has one more element. -/
theorem eq_or_insert_or_erase_of_card_symmDiff_le_one {t u : Finset ι} (h : #(t ∆ u) ≤ 1) :
    t = u ∨ (∃ a ∉ u, t = insert a u) ∨ ∃ a ∈ u, t = u.erase a := by
  rcases (t ∆ u).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · exact .inl (symmDiff_eq_bot.1 h0)
  rcases mem_symmDiff.1 ha with ⟨hat, hau⟩ | ⟨hau, hat⟩
  · rw [symmDiff_comm] at h
    exact .inr (.inl ⟨a, hau, (insert_eq_of_card_symmDiff_le_one h hau hat).symm⟩)
  · refine .inr (.inr ⟨a, hau, ?_⟩)
    rw [← insert_eq_of_card_symmDiff_le_one h hat hau, erase_insert hat]

/-- Removing an element moves a set by at most one in the Hamming distance. -/
theorem card_erase_symmDiff_le_one (t : Finset ι) (a : ι) : #(t ∆ t.erase a) ≤ 1 := by
  rw [symmDiff_comm, symmDiff_of_le (erase_subset a t)]
  refine (card_le_card (t := {a}) fun i hi ↦ ?_).trans_eq (card_singleton a)
  simp only [mem_sdiff, mem_erase, not_and] at hi
  by_contra h
  exact hi.2 (fun h' ↦ h (mem_singleton.2 h')) hi.1

end Finset
