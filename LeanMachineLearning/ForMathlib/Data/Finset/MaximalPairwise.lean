/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Maximal separated subsets of bounded size

Let `R` be a symmetric irreflexive relation, to be read as "far apart". If the finite subsets of
`F` whose elements are pairwise far apart have at most `N` elements, then one of them is maximal:
every element of `F` is close to one of its elements. This turns a bound on packing numbers into a
bound on covering numbers, for any notion of closeness. That a maximal separated set is a cover is
Mathlib's `SetRel.IsCover.of_maximal_isSeparated`; the content here is that a bound on the size of
separated finite sets gives a finite maximal one.

## Main results

* `exists_finset_pairwise_forall_not`
* `exists_finset_cover_of_log_card_le`: the same with a bound on `log` of the cardinality.
-/

public section

open Finset

/-- **A bounded separated set which cannot be enlarged**: let `R` be symmetric and irreflexive, and
let every finite `G ⊆ F` with pairwise related elements have at most `N` elements. Then there is
such a `G` with every `f ∈ F` unrelated to some element of `G`. -/
theorem exists_finset_pairwise_forall_not {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) (hirr : ∀ a, ¬ R a a) {F : Set α} {N : ℕ}
    (hN : ∀ G : Finset α, (G : Set α) ⊆ F → (G : Set α).Pairwise R → #G ≤ N) :
    ∃ G : Finset α, (G : Set α) ⊆ F ∧ (G : Set α).Pairwise R ∧ ∀ f ∈ F, ∃ g ∈ G, ¬ R f g := by
  classical
  let P (n : ℕ) : Prop := ∃ G : Finset α, ((G : Set α) ⊆ F ∧ (G : Set α).Pairwise R) ∧ #G = n
  have hP0 : P 0 := ⟨∅, by simp, card_empty⟩
  obtain ⟨G, hG, hmax⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨G, hG.1, hG.2, fun f hf => ?_⟩
  by_contra! hcon
  have hfG : f ∉ G := fun h => hirr f (hcon f h)
  have hins : ((insert f G : Finset α) : Set α) ⊆ F ∧
      ((insert f G : Finset α) : Set α).Pairwise R := by
    rw [coe_insert]
    exact ⟨Set.insert_subset hf hG.1,
      hG.2.insert fun g hg _ => ⟨hcon g hg, hsymm _ _ (hcon g hg)⟩⟩
  have h := Nat.le_findGreatest (P := P) (hN _ hins.1 hins.2) ⟨_, hins, rfl⟩
  rw [card_insert_of_notMem hfG] at h
  omega

/-- **From packing to covering**: if every finite `G ⊆ F` with pairwise related elements has
`log #G ≤ B`, then there is such a `G` with every `f ∈ F` unrelated to some element of `G`. -/
theorem exists_finset_cover_of_log_card_le {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) (hirr : ∀ a, ¬ R a a) {F : Set α} {B : ℝ}
    (hB : ∀ G : Finset α, (G : Set α) ⊆ F → (G : Set α).Pairwise R → Real.log #G ≤ B) :
    ∃ G : Finset α, (G : Set α) ⊆ F ∧ Real.log #G ≤ B ∧ ∀ f ∈ F, ∃ g ∈ G, ¬ R f g := by
  have hcard (G : Finset α) (hG : (G : Set α) ⊆ F) (hR : (G : Set α).Pairwise R) :
      #G ≤ ⌊Real.exp B⌋₊ := by
    refine Nat.le_floor ?_
    rcases Nat.eq_zero_or_pos #G with h0 | h0
    · simp [h0, (Real.exp_pos B).le]
    exact (Real.log_le_iff_le_exp (by exact_mod_cast h0)).1 (hB G hG hR)
  obtain ⟨G, hGF, hR, hcov⟩ := exists_finset_pairwise_forall_not hsymm hirr hcard
  exact ⟨G, hGF, hB G hGF hR, hcov⟩
