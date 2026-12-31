/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Maximal disjoint subfamilies of sets with measure bounded below

In a finite measure space, a disjoint family of sets of measure at least `c > 0` has at most
`μ univ / c` members. So a family of such sets has a finite maximal disjoint subfamily, and every
member of the family meets one of the subfamily. For the translates `x + A` of a set `A` this is the
volume argument for covering numbers: if `x + A` meets `y + A`, then `x ∈ y + (A - A)`. For finite
sets it is Ruzsa's covering lemma, `Set.ruzsa_covering_add`.

## Main results

* `MeasureTheory.exists_finset_pairwiseDisjoint_card_mul_le`: the finite maximal subfamily, with the
  bound on its cardinality.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 5.13 and Problem 6.3.
-/

public section

open Set

namespace MeasureTheory

/-- **Volume argument for coverings.** Let `V x`, `x ∈ K`, be sets of measure at least `c > 0` in a
finite measure space. Then there is a finite set `F ⊆ K` with `#F * c ≤ μ univ` such that the sets
`V y`, `y ∈ F`, are disjoint and every `V x`, `x ∈ K`, meets one of them. -/
theorem exists_finset_pairwiseDisjoint_card_mul_le {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Set X} {V : X → Set Ω} {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ K, NullMeasurableSet (V x) μ) (h : ∀ x ∈ K, c ≤ μ.real (V x)) :
    ∃ F : Finset X, ↑F ⊆ K ∧ (F : Set X).PairwiseDisjoint V ∧
      (∀ x ∈ K, ∃ y ∈ F, (V x ∩ V y).Nonempty) ∧ F.card * c ≤ μ.real univ := by
  classical
  have hcard (F : Finset X) (hFK : ↑F ⊆ K) (hF : (F : Set X).PairwiseDisjoint V) :
      F.card * c ≤ μ.real univ := by
    calc F.card * c ≤ ∑ x ∈ F, μ.real (V x) := by
          simpa using F.card_nsmul_le_sum _ c fun x hx => h x (hFK hx)
      _ = μ.real (⋃ x ∈ F, V x) :=
          (measureReal_biUnion_finset₀ (hF.mono_on fun _ _ => le_rfl).aedisjoint
            fun x hx => hV x (hFK hx)).symm
      _ ≤ μ.real univ := measureReal_mono (subset_univ _)
  let C : Set ℕ := {n | ∃ F : Finset X, ↑F ⊆ K ∧ (F : Set X).PairwiseDisjoint V ∧ F.card = n}
  have hC : BddAbove C := by
    refine ⟨⌊μ.real univ / c⌋₊, ?_⟩
    rintro n ⟨F, hFK, hF, rfl⟩
    exact Nat.le_floor ((le_div_iff₀ hc).2 (hcard F hFK hF))
  obtain ⟨F, hFK, hF, hn⟩ := Nat.sSup_mem (s := C) ⟨0, ∅, by simp⟩ hC
  refine ⟨F, hFK, hF, fun x hx => ?_, hcard F hFK hF⟩
  by_contra! hne
  have hxF : x ∉ F := fun hxF => by
    have := hne x hxF
    rw [inter_self] at this
    have h0 := h x hx
    rw [this, measureReal_empty] at h0
    exact hc.not_ge h0
  have hle : (insert x F).card ≤ sSup C := by
    refine le_csSup hC ⟨insert x F, ?_, ?_, rfl⟩
    · rw [Finset.coe_insert, insert_subset_iff]
      exact ⟨hx, hFK⟩
    · rw [Finset.coe_insert]
      exact hF.insert fun y hy _ => disjoint_iff_inter_eq_empty.2 (hne y hy)
  rw [Finset.card_insert_of_notMem hxF, hn] at hle
  lia

end MeasureTheory
