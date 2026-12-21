/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset

/-!
# The sandwich theorem for set functions

Between a supermodular set function `p` and a submodular set function `q ≥ p` there is a modular
one `s ↦ c + ∑ i ∈ s, w i` (A. Frank, *An algorithm for submodular functions on graphs*, 1982).

## Main result

* `Finset.exists_modular_between`
-/

@[expose] public section

namespace Finset

variable {ι α : Type*} [DecidableEq ι] [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- **The sandwich theorem**: if `p` is supermodular and `q` is submodular on the subsets of `u`,
and `p ≤ q` there, then some modular function lies between them.

Informal proof: induct on `u`.  To remove `a`, note that `p (s ∪ a) - q s ≤ q (t ∪ a) - p t` for
all `s, t`, by supermodularity of `p`, `p ≤ q` and submodularity of `q`; choose the weight `β` of
`a` between the two.  Then `s ↦ max (p s) (p (s ∪ a) - β)` is supermodular,
`s ↦ min (q s) (q (s ∪ a) - β)` is submodular, and the first is at most the second. -/
theorem exists_modular_between (u : Finset ι) (p q : Finset ι → α)
    (hp : ∀ s ⊆ u, ∀ t ⊆ u, p s + p t ≤ p (s ∪ t) + p (s ∩ t))
    (hq : ∀ s ⊆ u, ∀ t ⊆ u, q (s ∪ t) + q (s ∩ t) ≤ q s + q t)
    (hpq : ∀ s ⊆ u, p s ≤ q s) :
    ∃ (c : α) (w : ι → α), ∀ s ⊆ u, p s ≤ c + ∑ i ∈ s, w i ∧ c + ∑ i ∈ s, w i ≤ q s := by
  induction u using Finset.induction_on generalizing p q with
  | empty =>
    refine ⟨p ∅, 0, fun s hs => ?_⟩
    obtain rfl := subset_empty.1 hs
    simp [hpq ∅ subset_rfl]
  | @insert a u ha ih =>
    have hsub {s : Finset ι} (hs : s ⊆ u) : s ⊆ insert a u := hs.trans (subset_insert _ _)
    have hins {s : Finset ι} (hs : s ⊆ u) : insert a s ⊆ insert a u := insert_subset_insert _ hs
    have hna {s : Finset ι} (hs : s ⊆ u) : a ∉ s := fun h => ha (hs h)
    -- the weight of `a`
    have hne : u.powerset.Nonempty := ⟨∅, empty_mem_powerset _⟩
    set β := u.powerset.sup' hne fun s => p (insert a s) - q s with hβ
    have hlow {s : Finset ι} (hs : s ⊆ u) : p (insert a s) - q s ≤ β :=
      le_sup' (fun s => p (insert a s) - q s) (mem_powerset.2 hs)
    have hhigh {t : Finset ι} (ht : t ⊆ u) : β ≤ q (insert a t) - p t := by
      refine sup'_le _ _ fun s hs => ?_
      rw [mem_powerset] at hs
      rw [sub_le_sub_iff]
      have h1 := hp _ (hins hs) _ (hsub ht)
      have h2 := hq _ (hins ht) _ (hsub hs)
      rw [insert_union, insert_inter_of_notMem (hna ht)] at h1
      rw [insert_union, insert_inter_of_notMem (hna hs), union_comm t, inter_comm t] at h2
      exact h1.trans ((add_le_add (hpq _ (hins (union_subset hs ht)))
        (hpq _ (hsub (inter_subset_left.trans hs)))).trans h2)
    set p' : Finset ι → α := fun s => max (p s) (p (insert a s) - β) with hp'def
    set q' : Finset ι → α := fun s => min (q s) (q (insert a s) - β) with hq'def
    have hp' : ∀ s ⊆ u, ∀ t ⊆ u, p' s + p' t ≤ p' (s ∪ t) + p' (s ∩ t) := by
      intro s hs t ht
      simp only [hp'def]
      have hU : p (s ∪ t) ≤ max (p (s ∪ t)) (p (insert a (s ∪ t)) - β) := le_max_left _ _
      have hU' : p (insert a (s ∪ t)) - β ≤ max (p (s ∪ t)) (p (insert a (s ∪ t)) - β) :=
        le_max_right _ _
      have hI : p (s ∩ t) ≤ max (p (s ∩ t)) (p (insert a (s ∩ t)) - β) := le_max_left _ _
      have hI' : p (insert a (s ∩ t)) - β ≤ max (p (s ∩ t)) (p (insert a (s ∩ t)) - β) :=
        le_max_right _ _
      rcases max_choice (p s) (p (insert a s) - β) with h | h <;>
        rcases max_choice (p t) (p (insert a t) - β) with h' | h' <;> rw [h, h']
      · exact (hp _ (hsub hs) _ (hsub ht)).trans (add_le_add hU hI)
      · have := hp _ (hsub hs) _ (hins ht)
        rw [union_insert, inter_insert_of_notMem (hna hs)] at this
        rw [← add_sub_assoc]
        refine (sub_le_sub_right this β).trans ?_
        rw [← sub_add_eq_add_sub]
        exact add_le_add hU' hI
      · have := hp _ (hins hs) _ (hsub ht)
        rw [insert_union, insert_inter_of_notMem (hna ht)] at this
        rw [sub_add_eq_add_sub]
        refine (sub_le_sub_right this β).trans ?_
        rw [← sub_add_eq_add_sub]
        exact add_le_add hU' hI
      · have := hp _ (hins hs) _ (hins ht)
        rw [← insert_union_distrib, ← insert_inter_distrib] at this
        rw [sub_add_sub_comm]
        refine (sub_le_sub_right this (β + β)).trans ?_
        rw [← sub_add_sub_comm]
        exact add_le_add hU' hI'
    have hq' : ∀ s ⊆ u, ∀ t ⊆ u, q' (s ∪ t) + q' (s ∩ t) ≤ q' s + q' t := by
      intro s hs t ht
      simp only [hq'def]
      have hU : min (q (s ∪ t)) (q (insert a (s ∪ t)) - β) ≤ q (s ∪ t) := min_le_left _ _
      have hU' : min (q (s ∪ t)) (q (insert a (s ∪ t)) - β) ≤ q (insert a (s ∪ t)) - β :=
        min_le_right _ _
      have hI : min (q (s ∩ t)) (q (insert a (s ∩ t)) - β) ≤ q (s ∩ t) := min_le_left _ _
      have hI' : min (q (s ∩ t)) (q (insert a (s ∩ t)) - β) ≤ q (insert a (s ∩ t)) - β :=
        min_le_right _ _
      rcases min_choice (q s) (q (insert a s) - β) with h | h <;>
        rcases min_choice (q t) (q (insert a t) - β) with h' | h' <;> rw [h, h']
      · exact (add_le_add hU hI).trans (hq _ (hsub hs) _ (hsub ht))
      · have := hq _ (hsub hs) _ (hins ht)
        rw [union_insert, inter_insert_of_notMem (hna hs)] at this
        rw [← add_sub_assoc]
        refine le_trans ?_ (sub_le_sub_right this β)
        rw [← sub_add_eq_add_sub]
        exact add_le_add hU' hI
      · have := hq _ (hins hs) _ (hsub ht)
        rw [insert_union, insert_inter_of_notMem (hna ht)] at this
        rw [sub_add_eq_add_sub]
        refine le_trans ?_ (sub_le_sub_right this β)
        rw [← sub_add_eq_add_sub]
        exact add_le_add hU' hI
      · have := hq _ (hins hs) _ (hins ht)
        rw [← insert_union_distrib, ← insert_inter_distrib] at this
        rw [sub_add_sub_comm]
        refine le_trans ?_ (sub_le_sub_right this (β + β))
        rw [← sub_add_sub_comm]
        exact add_le_add hU' hI'
    have hpq' : ∀ s ⊆ u, p' s ≤ q' s := by
      intro s hs
      refine max_le (le_min (hpq _ (hsub hs)) ?_) (le_min ?_ ?_)
      · exact le_sub_comm.1 (hhigh hs)
      · exact sub_le_comm.1 (hlow hs)
      · exact sub_le_sub_right (hpq _ (hins hs)) _
    obtain ⟨c, w, hcw⟩ := ih p' q' hp' hq' hpq'
    refine ⟨c, Function.update w a β, fun s hs => ?_⟩
    have hupd {t : Finset ι} (ht : a ∉ t) :
        ∑ i ∈ t, Function.update w a β i = ∑ i ∈ t, w i :=
      sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _
    by_cases has : a ∈ s
    · have ht : s.erase a ⊆ u := subset_insert_iff.1 hs
      have hsum : c + ∑ i ∈ s, Function.update w a β i = c + ∑ i ∈ s.erase a, w i + β := by
        rw [← add_sum_erase _ _ has, Function.update_self, hupd (notMem_erase _ _), add_comm β,
          add_assoc]
      obtain ⟨h1, h2⟩ := hcw _ ht
      rw [hsum]
      have h1' := (le_max_right _ _).trans h1
      have h2' := h2.trans (min_le_right _ _)
      rw [insert_erase has] at h1' h2'
      exact ⟨sub_le_iff_le_add.1 h1', le_sub_iff_add_le.1 h2'⟩
    · have ht : s ⊆ u := fun i hi => (mem_insert.1 (hs hi)).resolve_left fun h => has (h ▸ hi)
      rw [hupd has]
      exact ⟨(le_max_left _ _).trans (hcw _ ht).1, (hcw _ ht).2.trans (min_le_left _ _)⟩

end Finset
