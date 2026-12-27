/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Card

/-!
# Numbering a finite set along a relation

Let `r` be a relation on a finite set `s` such that every proper nonempty part of `s` is related to
an element outside of it. Then the elements of `s` can be numbered, starting with any one of them,
such that each is related to an earlier one. For the adjacency relation this is the numbering of the
vertices of a finite connected graph; for sets which meet, it is the numbering of a finite closed
cover of a connected space.

## Main results

* `Finset.exists_enumeration_of_forall_ssubset`: the numbering.
-/

public section

namespace Finset

/-- **Numbering a finite set along a relation**: suppose that every proper nonempty `t ⊂ s` has an
element `i` which is related to some `j ∈ s` outside of `t`, and let `i₀ ∈ s`. Then
`s = {p 0, …, p (|s| - 1)}` with `p 0 = i₀`, and each `p (k + 1)` is related to some `p (q k)` with
`q k ≤ k`. -/
theorem exists_enumeration_of_forall_ssubset {ι : Type*} {s : Finset ι} {r : ι → ι → Prop}
    (h : ∀ t ⊂ s, t.Nonempty → ∃ i ∈ t, ∃ j ∈ s, j ∉ t ∧ r j i) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∃ (p : ℕ → ι) (q : ℕ → ℕ), p 0 = i₀ ∧ (∀ i ∈ s, ∃ k < s.card, p k = i) ∧
      ∀ k, k + 1 < s.card → q k ≤ k ∧ r (p (k + 1)) (p (q k)) := by
  classical
  -- number the elements one after the other
  have key (n : ℕ) (hn : n < s.card) : ∃ (p : ℕ → ι) (q : ℕ → ℕ), p 0 = i₀ ∧
      (range (n + 1)).image p ⊆ s ∧ ((range (n + 1)).image p).card = n + 1 ∧
      ∀ k < n, q k ≤ k ∧ r (p (k + 1)) (p (q k)) := by
    induction n with
    | zero => exact ⟨fun _ ↦ i₀, id, rfl, by simpa using hi₀, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨p, q, h0, hps, hcard, hpq⟩ := ih (Nat.lt_of_succ_lt hn)
      obtain ⟨i, hi, j, hj, hjt, hij⟩ := h _
        (hps.ssubset_of_ne fun h ↦ by rw [h] at hcard; lia) ⟨p 0, mem_image_of_mem p (by simp)⟩
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hi
      have hm' : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      have himage : (range (n + 1 + 1)).image (Function.update p (n + 1) j) =
          insert j ((range (n + 1)).image p) := by
        rw [range_add_one, image_insert, Function.update_self]
        congr 1
        exact image_congr fun k hk ↦ Function.update_of_ne (mem_range.1 hk).ne _ _
      refine ⟨Function.update p (n + 1) j, Function.update q n m, ?_, ?_, ?_, fun k hk ↦ ?_⟩
      · rw [Function.update_of_ne (Nat.succ_ne_zero n).symm, h0]
      · rw [himage]
        exact insert_subset hj hps
      · rw [himage, card_insert_of_notMem hjt, hcard]
      · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk'
        · rw [Function.update_self, Function.update_self, Function.update_of_ne (by lia)]
          exact ⟨hm', hij⟩
        · have := (hpq k hk').1
          rw [Function.update_of_ne hk'.ne, Function.update_of_ne (by lia),
            Function.update_of_ne (by lia)]
          exact hpq k hk'
  have hpos : 0 < s.card := card_pos.2 ⟨i₀, hi₀⟩
  obtain ⟨p, q, h0, hps, hcard, hpq⟩ := key (s.card - 1) (Nat.sub_one_lt hpos.ne')
  rw [Nat.sub_add_cancel hpos] at hps hcard
  refine ⟨p, q, h0, fun i hi ↦ ?_, fun k hk ↦ hpq k (by lia)⟩
  rw [← eq_of_subset_of_card_le hps hcard.ge] at hi
  simpa using hi

end Finset
