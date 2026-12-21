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
  {u : Finset ι} {a : ι} {p q : Finset ι → α}

/-- **Maximizing over one element preserves supermodularity**: if `p` is supermodular on the subsets
of `insert a u` and `a ∉ u`, then `s ↦ max (p s) (p (insert a s) - β)` is supermodular on the
subsets of `u`.

Informal proof: the maximum is that of `g x = p x - β [a ∈ x]` over the two sets `x` with
`x \ {a} = s`, and `g` is supermodular. -/
private theorem max_insert_add_max_insert_le (ha : a ∉ u)
    (hp : ∀ s ⊆ insert a u, ∀ t ⊆ insert a u, p s + p t ≤ p (s ∪ t) + p (s ∩ t)) (β : α)
    {s t : Finset ι} (hs : s ⊆ u) (ht : t ⊆ u) :
    max (p s) (p (insert a s) - β) + max (p t) (p (insert a t) - β) ≤
      max (p (s ∪ t)) (p (insert a (s ∪ t)) - β) +
        max (p (s ∩ t)) (p (insert a (s ∩ t)) - β) := by
  set g : Finset ι → α := fun x => p x - if a ∈ x then β else 0 with hg
  have hg_le (x : Finset ι) : g x ≤ max (p (x.erase a)) (p (insert a (x.erase a)) - β) := by
    by_cases hx : a ∈ x
    · simp only [hg, ite_eq_left hx, insert_erase hx, le_max_right]
    · simp only [hg, ite_eq_right hx, sub_zero, erase_eq_of_notMem hx, le_max_left]
  have hfib {s : Finset ι} (hs : s ⊆ u) : ∃ x ⊆ insert a u, x.erase a = s ∧
      max (p s) (p (insert a s) - β) = g x := by
    have has : a ∉ s := fun h => ha (hs h)
    rcases max_choice (p s) (p (insert a s) - β) with h | h
    · exact ⟨s, hs.trans (subset_insert _ _), erase_eq_of_notMem has, by simp [h, hg, has]⟩
    · exact ⟨insert a s, insert_subset_insert _ hs, erase_insert has, by simp [h, hg]⟩
  obtain ⟨x, hx, hxs, hxg⟩ := hfib hs
  obtain ⟨y, hy, hyt, hyg⟩ := hfib ht
  have hsuper : g x + g y ≤ g (x ∪ y) + g (x ∩ y) := by
    have hmod : ((if a ∈ x ∪ y then β else 0) + if a ∈ x ∩ y then β else 0) =
        (if a ∈ x then β else 0) + if a ∈ y then β else 0 := by
      by_cases h : a ∈ x <;> by_cases h' : a ∈ y <;> simp [h, h']
    simp only [hg, sub_add_sub_comm, hmod]
    exact sub_le_sub_right (hp x hx y hy) _
  have hunion : (x ∪ y).erase a = s ∪ t := by rw [erase_union_distrib, hxs, hyt]
  have hinter : (x ∩ y).erase a = s ∩ t := by
    rw [← hxs, ← hyt, erase_inter, inter_erase, erase_idem]
  rw [hxg, hyg, ← hunion, ← hinter]
  exact hsuper.trans (add_le_add (hg_le _) (hg_le _))

/-- A weight for `a` which separates the increments of `p` and `q`. -/
private theorem exists_between_insert_sub (ha : a ∉ u)
    (hp : ∀ s ⊆ insert a u, ∀ t ⊆ insert a u, p s + p t ≤ p (s ∪ t) + p (s ∩ t))
    (hq : ∀ s ⊆ insert a u, ∀ t ⊆ insert a u, q (s ∪ t) + q (s ∩ t) ≤ q s + q t)
    (hpq : ∀ s ⊆ insert a u, p s ≤ q s) :
    ∃ β : α, (∀ s ⊆ u, p (insert a s) - q s ≤ β) ∧ ∀ t ⊆ u, β ≤ q (insert a t) - p t := by
  have hsub {s : Finset ι} (hs : s ⊆ u) : s ⊆ insert a u := hs.trans (subset_insert _ _)
  have hins {s : Finset ι} (hs : s ⊆ u) : insert a s ⊆ insert a u := insert_subset_insert _ hs
  have hna {s : Finset ι} (hs : s ⊆ u) : a ∉ s := fun h => ha (hs h)
  have hne : u.powerset.Nonempty := ⟨∅, empty_mem_powerset _⟩
  refine ⟨u.powerset.sup' hne fun s => p (insert a s) - q s,
    fun s hs => le_sup' (fun s => p (insert a s) - q s) (mem_powerset.2 hs),
    fun t ht => sup'_le _ _ fun s hs => ?_⟩
  rw [mem_powerset] at hs
  rw [sub_le_sub_iff]
  have h1 := hp _ (hins hs) _ (hsub ht)
  have h2 := hq _ (hins ht) _ (hsub hs)
  rw [insert_union, insert_inter_of_notMem (hna ht)] at h1
  rw [insert_union, insert_inter_of_notMem (hna hs), union_comm t, inter_comm t] at h2
  calc p (insert a s) + p t ≤ p (insert a (s ∪ t)) + p (s ∩ t) := h1
    _ ≤ q (insert a (s ∪ t)) + q (s ∩ t) := add_le_add (hpq _ (hins (union_subset hs ht)))
        (hpq _ (hsub (inter_subset_left.trans hs)))
    _ ≤ q (insert a t) + q s := h2

/-- **The sandwich theorem**: if `p` is supermodular and `q` is submodular on the subsets of `u`,
and `p ≤ q` there, then some modular function lies between them.

Informal proof: induct on `u`.  To remove `a`, choose the weight `β` of `a` with
`p (s ∪ a) - q s ≤ β ≤ q (t ∪ a) - p t` for all `s, t`.  Then `s ↦ max (p s) (p (s ∪ a) - β)` is
supermodular, `s ↦ min (q s) (q (s ∪ a) - β)` is submodular, and the first is at most the second. -/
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
    obtain ⟨β, hlow, hhigh⟩ := exists_between_insert_sub ha hp hq hpq
    -- the case of `q` is that of `p`, applied to `-q` and `-β`
    have hneg (s : Finset ι) : max (-q s) (-q (insert a s) - -β) =
        -min (q s) (q (insert a s) - β) := by
      rw [← max_neg_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
    have hq' : ∀ s ⊆ u, ∀ t ⊆ u,
        min (q (s ∪ t)) (q (insert a (s ∪ t)) - β) + min (q (s ∩ t)) (q (insert a (s ∩ t)) - β) ≤
          min (q s) (q (insert a s) - β) + min (q t) (q (insert a t) - β) := fun s hs t ht => by
      have h := max_insert_add_max_insert_le (p := fun s => -q s) ha (fun s hs t ht => by
        simpa only [neg_add] using neg_le_neg (hq s hs t ht)) (-β) hs ht
      simpa only [hneg, ← neg_add, neg_le_neg_iff] using h
    have hpq' : ∀ s ⊆ u,
        max (p s) (p (insert a s) - β) ≤ min (q s) (q (insert a s) - β) := fun s hs =>
      max_le (le_min (hpq _ (hsub hs)) (le_sub_comm.1 (hhigh s hs)))
        (le_min (sub_le_comm.1 (hlow s hs)) (sub_le_sub_right (hpq _ (hins hs)) _))
    obtain ⟨c, w, hcw⟩ := ih _ _
      (fun s hs t ht => max_insert_add_max_insert_le ha hp β hs ht) hq' hpq'
    refine ⟨c, Function.update w a β, fun s hs => ?_⟩
    have hupd {t : Finset ι} (ht : a ∉ t) :
        ∑ i ∈ t, Function.update w a β i = ∑ i ∈ t, w i :=
      sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _
    by_cases has : a ∈ s
    · have ht : s.erase a ⊆ u := subset_insert_iff.1 hs
      have hsum : c + ∑ i ∈ s, Function.update w a β i = c + ∑ i ∈ s.erase a, w i + β := by
        rw [← add_sum_erase _ _ has, Function.update_self, hupd (notMem_erase _ _), add_comm β,
          add_assoc]
      have h1 := (le_max_right _ _).trans (hcw _ ht).1
      have h2 := (hcw _ ht).2.trans (min_le_right _ _)
      rw [insert_erase has] at h1 h2
      rw [hsum]
      exact ⟨sub_le_iff_le_add.1 h1, le_sub_iff_add_le.1 h2⟩
    · have ht : s ⊆ u := fun i hi => (mem_insert.1 (hs hi)).resolve_left fun h => has (h ▸ hi)
      rw [hupd has]
      exact ⟨(le_max_left _ _).trans (hcw _ ht).1, (hcw _ ht).2.trans (min_le_left _ _)⟩

end Finset
