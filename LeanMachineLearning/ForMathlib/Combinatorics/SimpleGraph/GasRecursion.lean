/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Sym
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Branching recursion for a gas with a pair weight

A gas on a set of points with pair weight `f` gives a finite set `S` of points the weight
`∏ (1 + f e)`, over the pairs `e` of distinct points of `S`. If the points split into branches that
do not interact, the partition function is the product of those of the branches. If in addition a
root point interacts with one point of each branch only, the partition function with the root
occupied is again a product over the branches.

## Main results

* `GasRecursion.sum_powerset_biUnion`: the partition function of non-interacting branches.
* `GasRecursion.sum_powerset_biUnion_root`: the partition function of branches with an occupied
  root.

## References

* R. J. Baxter, *Exactly Solved Models in Statistical Mechanics*, Academic Press, 1982,
  Chapter 4 (the recursion on the Bethe lattice).
-/

public section

open Finset PowerSeries

namespace GasRecursion

variable {V ι R : Type*} [DecidableEq V] [CommRing R] (f : Sym2 V → R)

local notation "w[" S "]" => ∏ e ∈ Finset.sym2 S with ¬Sym2.IsDiag e, (1 + f e)

/-- Adding a point multiplies the weight by its interactions with the points present. -/
lemma weight_insert {v : V} {S : Finset V} (hv : v ∉ S) :
    w[insert v S] = (∏ u ∈ S, (1 + f s(v, u))) * w[S] := by
  rw [sym2_insert, filter_union, prod_union]
  · congr 1
    have e : (insert v S).filter (fun u ↦ ¬s(v, u).IsDiag) = S := by
      ext u
      simp only [mem_filter, mem_insert, Sym2.mk_isDiag_iff]
      grind
    rw [filter_image, e, prod_image fun a _ b _ h ↦ Sym2.congr_right.1 h]
  · refine disjoint_left.2 fun e h1 h2 ↦ ?_
    obtain ⟨u, -, rfl⟩ := mem_image.1 (mem_filter.1 h1).1
    exact hv (mem_sym2_iff.1 (mem_filter.1 h2).1 v (Sym2.mem_mk_left v u))

/-- The weight of two non-interacting sets of points is the product of their weights. -/
lemma weight_union {P Q : Finset V} (h : Disjoint P Q) (h0 : ∀ a ∈ P, ∀ b ∈ Q, f s(a, b) = 0) :
    w[P ∪ Q] = w[P] * w[Q] := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert v Q hv ih =>
    rw [disjoint_insert_right] at h
    have hv' : v ∉ P ∪ Q := by simp [h.1, hv]
    rw [union_insert, weight_insert f hv', weight_insert f hv, prod_union h.2,
      prod_eq_one fun u hu ↦ by rw [Sym2.eq_swap, h0 u hu v (mem_insert_self _ _), add_zero],
      one_mul, ih h.2 fun a ha b hb ↦ h0 a ha b (mem_insert_of_mem hb)]
    ring

/-- A sum over the subsets of a disjoint union is a double sum. -/
lemma sum_powerset_union {M : Type*} [AddCommMonoid M] {A B : Finset V} (h : Disjoint A B)
    (F : Finset V → M) :
    ∑ S ∈ (A ∪ B).powerset, F S = ∑ P ∈ A.powerset, ∑ Q ∈ B.powerset, F (P ∪ Q) := by
  rw [← sum_product']
  refine sum_nbij' (fun S ↦ (S ∩ A, S ∩ B)) (fun p ↦ p.1 ∪ p.2) (fun S _ ↦ ?_) (fun p hp ↦ ?_)
    (fun S hS ↦ ?_) (fun p hp ↦ ?_) (fun S hS ↦ ?_)
  · simp
  · simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hS)]
  · simp only [mem_product, mem_powerset] at hp
    have h1 : p.2 ∩ A = ∅ := disjoint_iff_inter_eq_empty.1 (h.symm.mono_left hp.2)
    have h2 : p.1 ∩ B = ∅ := disjoint_iff_inter_eq_empty.1 (h.mono_left hp.1)
    rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.2 hp.1,
      inter_eq_left.2 hp.2, h1, h2, union_empty, empty_union]
  · rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hS)]

/-- The partition function of branches that do not interact factorizes, also when the weight of
each branch carries a factor depending on the occupied points of that branch. -/
theorem sum_powerset_biUnion (s : Finset ι) (A : ι → Finset V)
    (hA : (s : Set ι).PairwiseDisjoint A)
    (h0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, f s(a, b) = 0)
    (g : ι → Finset V → R) :
    ∑ S ∈ (s.biUnion A).powerset, monomial #S (w[S] * ∏ i ∈ s, g i (S ∩ A i)) =
      ∏ i ∈ s, ∑ S ∈ (A i).powerset, monomial #S (w[S] * g i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    have hd : Disjoint (A t) (s.biUnion A) := (disjoint_biUnion_right _ _ _).2 fun i hi ↦
      hA (mem_insert_self t s) (mem_insert_of_mem hi) fun h ↦ ht (h ▸ hi)
    have h0' : ∀ a ∈ A t, ∀ b ∈ s.biUnion A, f s(a, b) = 0 := fun a ha b hb ↦ by
      obtain ⟨i, hi, hb⟩ := mem_biUnion.1 hb
      exact h0 t (mem_insert_self t s) i (mem_insert_of_mem hi) (fun h ↦ ht (h ▸ hi)) a ha b hb
    rw [biUnion_insert, sum_powerset_union hd, prod_insert ht,
      ← ih (hA.subset (by simp)) fun i hi j hj ↦
        h0 i (mem_insert_of_mem hi) j (mem_insert_of_mem hj), sum_mul_sum]
    refine sum_congr rfl fun P hP ↦ sum_congr rfl fun Q hQ ↦ ?_
    rw [mem_powerset] at hP hQ
    have hPQ : Disjoint P Q := hd.mono hP hQ
    have hPt : (P ∪ Q) ∩ A t = P := by
      rw [union_inter_distrib_right, inter_eq_left.2 hP,
        disjoint_iff_inter_eq_empty.1 (hd.symm.mono_left hQ), union_empty]
    have hQi : ∀ i ∈ s, (P ∪ Q) ∩ A i = Q ∩ A i := fun i hi ↦ by
      have : P ∩ A i = ∅ := disjoint_iff_inter_eq_empty.1
        (hd.mono hP (subset_biUnion_of_mem A hi))
      rw [union_inter_distrib_right, this, empty_union]
    rw [monomial_mul_monomial, ← card_union_of_disjoint hPQ,
      weight_union f hPQ fun a ha b hb ↦ h0' a (hP ha) b (hQ hb), prod_insert ht, hPt,
      prod_congr rfl fun i hi ↦ congrArg (g i) (hQi i hi)]
    congr 1
    ring

/-- **The partition function with an occupied root.** If a root interacts in each branch `i` only
with the point `c i` (which need not
belong to the branch), with weight `q`, the sum over the occupations containing the root factorizes
over the branches. -/
theorem sum_powerset_biUnion_root (s : Finset ι) (A : ι → Finset V)
    (hA : (s : Set ι).PairwiseDisjoint A)
    (h0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, f s(a, b) = 0)
    {r : V} (hr : r ∉ s.biUnion A) (c : ι → V) (q : R)
    (hq : ∀ i ∈ s, f s(r, c i) = q - 1) (hr0 : ∀ i ∈ s, ∀ a ∈ A i, a ≠ c i → f s(r, a) = 0) :
    ∑ S ∈ (s.biUnion A).powerset, monomial (#S + 1) w[insert r S] =
      PowerSeries.X * ∏ i ∈ s, ∑ S ∈ (A i).powerset,
        monomial #S (w[S] * if c i ∈ S then q else 1) := by
  classical
  rw [← sum_powerset_biUnion f s A hA h0 fun i S ↦ if c i ∈ S then q else 1, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [mem_powerset] at hS
  have hr' : r ∉ S := fun h ↦ hr (hS h)
  have e : ∏ u ∈ S, (1 + f s(r, u)) = ∏ i ∈ s, if c i ∈ S ∩ A i then q else 1 := by
    have hS' : S = s.biUnion fun i ↦ S ∩ A i := by
      ext a
      simp only [mem_biUnion, mem_inter]
      exact ⟨fun ha ↦ by
        obtain ⟨i, hi, hai⟩ := mem_biUnion.1 (hS ha)
        exact ⟨i, hi, ha, hai⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
    conv_lhs => rw [hS']
    rw [prod_biUnion (hA.mono fun i ↦ inter_subset_right)]
    refine prod_congr rfl fun i hi ↦ ?_
    have h1 : ∀ a ∈ S ∩ A i, a ≠ c i → 1 + f s(r, a) = 1 := fun a ha hac ↦ by
      rw [hr0 i hi a (mem_inter.1 ha).2 hac, add_zero]
    split_ifs with h
    · rw [prod_eq_single_of_mem (c i) h h1, hq i hi, add_sub_cancel]
    · exact prod_eq_one fun a ha ↦ h1 a ha fun hac ↦ h (hac ▸ ha)
  rw [weight_insert f hr', e, mul_comm (∏ i ∈ s, _)]
  ext n
  cases n with
  | zero => simp [coeff_monomial]
  | succ n => simp [coeff_monomial, coeff_succ_X_mul]

end GasRecursion
