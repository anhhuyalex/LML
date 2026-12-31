/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SetFamily.HammingNeighbourhood
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Combinatorics.Colex
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The simplicial order on finite sets

In the simplicial order a set comes first if it has less elements, or if it has the same number of
elements and the largest element of the symmetric difference belongs to it. The order is given here
by an injective map `Finset.simplicialKey` to a linear order. An initial segment of the subsets of
`s` is a family `𝒮` with `∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮`.

The book of Boucheron, Lugosi and Massart uses the smallest index in place of the largest one. This
is the same order for the reversed order of the indices.

## Main results

* `Finset.exists_initSeg_card_eq`, `Finset.subset_total_of_initSeg`: for any injective map to a
  linear order there are initial segments of every size, and they are nested.
* `Finset.sum_lt_sum_of_initSeg`: an initial segment is the only minimizer of the sum of an
  increasing function among the sets of its size.
* `Finset.mem_filter_symmDiff_le_one_of_simplicialKey_lt`: the Hamming neighbourhood of an initial
  segment of the simplicial order is an initial segment.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 7.3.
-/

public section

open scoped symmDiff

namespace Finset

section InitialSegment

variable {α β : Type*} [LinearOrder β] {f : α → β} {P 𝒮 𝒯 : Finset α}

/-- There are initial segments of every size, for the order given by an injective function. -/
theorem exists_initSeg_card_eq (f : α → β) {n : ℕ} (hn : n ≤ #P) :
    ∃ 𝒮 ⊆ P, #𝒮 = n ∧ ∀ t ∈ 𝒮, ∀ u ∈ P, f u < f t → u ∈ 𝒮 := by
  classical
  induction n with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨𝒮, h𝒮, hcard, hinit⟩ := ih (Nat.le_of_succ_le hn)
    have hne : (P \ 𝒮).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset h𝒮]; omega)
    obtain ⟨x, hx, hmin⟩ := exists_min_image (P \ 𝒮) f hne
    obtain ⟨hxP, hx𝒮⟩ := mem_sdiff.1 hx
    refine ⟨insert x 𝒮, insert_subset hxP h𝒮, by rw [card_insert_of_notMem hx𝒮, hcard], ?_⟩
    intro t ht u hu hut
    by_contra hu'
    have hxu := hmin u (mem_sdiff.2 ⟨hu, fun h ↦ hu' (mem_insert_of_mem h)⟩)
    rcases mem_insert.1 ht with rfl | ht
    · exact hxu.not_gt hut
    · exact hu' (mem_insert_of_mem (hinit t ht u hu hut))

/-- Of two initial segments one contains the other. -/
theorem subset_total_of_initSeg (hf : Set.InjOn f P) (h𝒮 : 𝒮 ⊆ P) (h𝒯 : 𝒯 ⊆ P)
    (h𝒮' : ∀ t ∈ 𝒮, ∀ u ∈ P, f u < f t → u ∈ 𝒮) (h𝒯' : ∀ t ∈ 𝒯, ∀ u ∈ P, f u < f t → u ∈ 𝒯) :
    𝒮 ⊆ 𝒯 ∨ 𝒯 ⊆ 𝒮 := by
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := not_subset.1 h.1
  obtain ⟨y, hy, hy'⟩ := not_subset.1 h.2
  rcases lt_trichotomy (f x) (f y) with hxy | hxy | hxy
  · exact hx' (h𝒯' y hy x (h𝒮 hx) hxy)
  · exact hx' (hf (h𝒮 hx) (h𝒯 hy) hxy ▸ hy)
  · exact hy' (h𝒮' x hx y (h𝒯 hy) hxy)

/-- An initial segment has the smallest sum of an increasing function, among the sets of the same
size, and it is the only minimizer. -/
theorem sum_lt_sum_of_initSeg (hf : Set.InjOn f P) {M : Type*} [AddCommMonoid M]
    [LinearOrder M] [IsOrderedCancelAddMonoid M] {g : α → M}
    (hg : ∀ t ∈ P, ∀ u ∈ P, f u < f t → g u < g t) (h𝒮 : 𝒮 ⊆ P) (h𝒯 : 𝒯 ⊆ P)
    (h𝒮' : ∀ t ∈ 𝒮, ∀ u ∈ P, f u < f t → u ∈ 𝒮) (hcard : #𝒮 = #𝒯) (hne : 𝒮 ≠ 𝒯) :
    ∑ t ∈ 𝒮, g t < ∑ t ∈ 𝒯, g t := by
  classical
  have hcard' : #(𝒮 \ 𝒯) = #(𝒯 \ 𝒮) := card_sdiff_comm hcard
  have h1 : (𝒯 \ 𝒮).Nonempty := sdiff_nonempty.2 fun h ↦
    hne (eq_of_subset_of_card_le h hcard.le).symm
  have h2 : (𝒮 \ 𝒯).Nonempty := card_pos.1 (hcard' ▸ card_pos.2 h1)
  obtain ⟨x, hx, hmin⟩ := exists_min_image (𝒯 \ 𝒮) g h1
  obtain ⟨hx𝒯, hx𝒮⟩ := mem_sdiff.1 hx
  have h3 : ∑ t ∈ 𝒮 \ 𝒯, g t < ∑ t ∈ 𝒯 \ 𝒮, g t := by
    refine lt_of_lt_of_le (sum_lt_sum_of_nonempty (g := fun _ ↦ g x) h2 fun t ht ↦ ?_) ?_
    · obtain ⟨ht𝒮, ht𝒯⟩ := mem_sdiff.1 ht
      rcases lt_trichotomy (f t) (f x) with h | h | h
      · exact hg x (h𝒯 hx𝒯) t (h𝒮 ht𝒮) h
      · exact absurd (hf (h𝒮 ht𝒮) (h𝒯 hx𝒯) h ▸ ht𝒮) hx𝒮
      · exact absurd (h𝒮' t ht𝒮 x (h𝒯 hx𝒯) h) hx𝒮
    · rw [sum_const, hcard']
      exact card_nsmul_le_sum _ _ _ hmin
  rw [← sum_inter_add_sum_sdiff 𝒮 𝒯, ← sum_inter_add_sum_sdiff 𝒯 𝒮, inter_comm 𝒯 𝒮]
  gcongr

end InitialSegment

variable {ι : Type*} [LinearOrder ι] {s t u : Finset ι} {a : ι}

/-- The **simplicial order** on finite sets, through an injective map to a linear order: a set comes
first if it has less elements, or if it has the same number of elements and the largest element of
the symmetric difference belongs to it. -/
def simplicialKey (s : Finset ι) : ℕ ×ₗ (Colex (Finset ι))ᵒᵈ :=
  toLex (#s, OrderDual.toDual (toColex s))

omit [LinearOrder ι] in
theorem simplicialKey_def (s : Finset ι) :
    simplicialKey s = toLex (#s, OrderDual.toDual (toColex s)) := (rfl)

omit [LinearOrder ι] in
theorem simplicialKey_injective : Function.Injective (simplicialKey (ι := ι)) := fun s t h ↦ by
  have h1 := congrArg Prod.snd (toLex.injective h)
  exact toColex.injective (OrderDual.toDual.injective h1)

theorem simplicialKey_lt_iff :
    simplicialKey s < simplicialKey t ↔ #s < #t ∨ #s = #t ∧ toColex t < toColex s := by
  simp [simplicialKey, Prod.Lex.toLex_lt_toLex]

theorem simplicialKey_lt_of_card_lt (h : #s < #t) : simplicialKey s < simplicialKey t :=
  simplicialKey_lt_iff.2 (.inl h)

theorem card_le_of_simplicialKey_le (h : simplicialKey s ≤ simplicialKey t) : #s ≤ #t :=
  not_lt.1 fun h' ↦ h.not_gt (simplicialKey_lt_of_card_lt h')

theorem simplicialKey_insert_lt_insert (hs : a ∉ s) (ht : a ∉ t) :
    simplicialKey (insert a s) < simplicialKey (insert a t) ↔
      simplicialKey s < simplicialKey t := by
  have h := Colex.toColex_sdiff_lt_toColex_sdiff (s := insert a t) (t := insert a s) (u := {a})
    (by simp) (by simp)
  rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert hs, erase_insert ht] at h
  rw [simplicialKey_lt_iff, simplicialKey_lt_iff, card_insert_of_notMem hs,
    card_insert_of_notMem ht, h, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- The Hamming neighbourhood of an initial segment of the simplicial order is an initial
segment. -/
theorem mem_filter_symmDiff_le_one_of_simplicialKey_lt {𝒮 : Finset (Finset ι)}
    (hS : ∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮) :
    ∀ t ∈ ({t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} : Finset (Finset ι)), ∀ u ∈ s.powerset,
      simplicialKey u < simplicialKey t →
        u ∈ ({t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} : Finset (Finset ι)) := by
  intro t ht u hu hut
  obtain ⟨-, v, hv, htv⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨hu, ?_⟩
  rcases lt_or_ge (simplicialKey u) (simplicialKey v) with huv | hvu
  · exact ⟨u, hS v hv u hu huv, by simp⟩
  rcases eq_or_insert_or_erase_of_card_symmDiff_le_one htv with rfl | ⟨a, hav, rfl⟩ | ⟨a, hav, rfl⟩
  · exact absurd hut hvu.not_gt
  swap
  · exact absurd (hut.trans (simplicialKey_lt_of_card_lt (card_erase_lt_of_mem hav))) hvu.not_gt
  have hsub (b : ι) : u.erase b ∈ s.powerset :=
    mem_powerset.2 ((erase_subset b u).trans (mem_powerset.1 hu))
  have h1 := card_le_of_simplicialKey_le hvu
  have hins := card_insert_of_notMem hav
  rcases simplicialKey_lt_iff.1 hut with h2 | ⟨h2, h3⟩
  · rcases u.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · have : v = ∅ := card_eq_zero.1 (Nat.le_zero.1 h1)
      exact ⟨v, hv, by simp [this]⟩
    · refine ⟨u.erase b, hS v hv _ (hsub b) (simplicialKey_lt_of_card_lt ?_),
        card_erase_symmDiff_le_one u b⟩
      have := card_erase_lt_of_mem hb
      omega
  · have hu0 : u.Nonempty := card_pos.1 (by omega)
    have h4 := Colex.erase_le_erase_min' h3.le h2.ge (mem_insert_self a v)
    rw [erase_insert hav] at h4
    refine ⟨u.erase (u.min' hu0), ?_, card_erase_symmDiff_le_one u _⟩
    rcases h4.eq_or_lt with h5 | h5
    · exact toColex.injective h5 ▸ hv
    · refine hS v hv _ (hsub _) (simplicialKey_lt_iff.2 (.inr ⟨?_, h5⟩))
      rw [card_erase_of_mem (min'_mem u hu0)]
      omega

end Finset
