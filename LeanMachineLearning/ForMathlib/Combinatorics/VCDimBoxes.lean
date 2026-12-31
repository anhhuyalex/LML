/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.VCDimSet
import Mathlib.Data.Fintype.Sum

/-!
# The Vapnik–Chervonenkis dimension of boxes

In a product of `d` linear orders the boxes `Icc a b` have VC dimension at most `2 d`: a box which
contains, for each coordinate, a point of a finite set `s` with the least and one with the greatest
value of the coordinate, contains `s`. If each factor has three points `l i < m i < u i`, the `2 d`
points which differ from `m` in one coordinate, where they are `l i` or `u i`, are shattered. So the
dimension is `2 d` if the factors are nontrivial and densely ordered, for example for the boxes of
`ℝ^d`.

## Main results

* `Set.vcDimSet_le_two_mul_card_of_forall_mem`: the upper bound `2 d` for classes of sets which are
  convex with respect to `d` functions with values in linear orders.
* `Set.vcDimSet_range_Icc_pi_le`: the upper bound for boxes.
* `Set.vcDimSet_le_two_of_ordConnected`: a class of order-connected sets has VC dimension at most
  `2`.
* `Set.vcDimSet_range_Icc_pi`: the value for densely ordered factors.

## References

* R. van Handel, *Probability in High Dimension*, Examples 7.9 and 7.14 (rectangles in the plane).
-/

public section

namespace Set

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, LinearOrder (α i)]

/-- Let `φ i` be `d` functions with values in linear orders, and let `C` be a class of sets such
that every `A ∈ C` contains each point `x` for which every `φ i x` lies between two values of `φ i`
on `A`. Then the VC dimension of `C` is at most `2 d`: a set of `C` which contains, for each `i`, a
point of a finite set `s` with the least and one with the greatest value of `φ i`, contains `s`. -/
theorem vcDimSet_le_two_mul_card_of_forall_mem {X : Type*} (φ : ∀ i, X → α i) {C : Set (Set X)}
    (hC : ∀ A ∈ C, ∀ x, (∀ i, ∃ a ∈ A, ∃ b ∈ A, φ i a ≤ φ i x ∧ φ i x ≤ φ i b) → x ∈ A) :
    C.vcDimSet ≤ 2 * Fintype.card ι := by
  classical
  refine vcDimSet_le_iff.2 fun s hs ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  choose m hm hmle using fun i ↦ s.exists_min_image (φ i) hne
  choose M hM hleM using fun i ↦ s.exists_max_image (φ i) hne
  let u := Finset.univ.image m ∪ Finset.univ.image M
  have hmu (i : ι) : m i ∈ u :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
  have hMu (i : ι) : M i ∈ u :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem M (Finset.mem_univ i))
  obtain ⟨A, hA, hp⟩ := hs u (Finset.union_subset (Finset.image_subset_iff.2 fun i _ ↦ hm i)
    (Finset.image_subset_iff.2 fun i _ ↦ hM i))
  have hsu : s ⊆ u := fun x hx ↦ (hp x hx).1 <| hC A hA x fun i ↦
    ⟨m i, (hp _ (hm i)).2 (hmu i), M i, (hp _ (hM i)).2 (hMu i), hmle i x hx, hleM i x hx⟩
  have hcard : s.card ≤ 2 * Fintype.card ι := by
    refine (Finset.card_le_card hsu).trans ((Finset.card_union_le _ _).trans ?_)
    rw [two_mul]
    exact add_le_add Finset.card_image_le Finset.card_image_le
  exact_mod_cast hcard

/-- The boxes in a product of `d` linear orders have VC dimension at most `2 d`. -/
theorem vcDimSet_range_Icc_pi_le :
    (range fun p : (∀ i, α i) × ∀ i, α i ↦ Icc p.1 p.2).vcDimSet ≤ 2 * Fintype.card ι := by
  refine vcDimSet_le_two_mul_card_of_forall_mem (fun i x ↦ x i) ?_
  rintro _ ⟨p, rfl⟩ x hx
  choose a ha b hb hax hxb using hx
  exact ⟨fun i ↦ ((ha i).1 i).trans (hax i), fun i ↦ (hxb i).trans ((hb i).2 i)⟩

/-- A class of order-connected sets in a linear order, for example of intervals of any kind, has VC
dimension at most `2`. -/
theorem vcDimSet_le_two_of_ordConnected {X : Type*} [LinearOrder X] {C : Set (Set X)}
    (hC : ∀ A ∈ C, A.OrdConnected) : C.vcDimSet ≤ 2 := by
  refine (vcDimSet_le_two_mul_card_of_forall_mem (fun _ : Unit ↦ id) fun A hA x hx ↦ ?_).trans
    (by simp)
  obtain ⟨a, ha, b, hb, hx⟩ := hx ()
  exact (hC A hA).out ha hb hx

/-- If each factor has three points `l i < m i < u i`, the boxes shatter a set of `2 d` points. -/
theorem le_vcDimSet_range_Icc_pi {l m u : ∀ i, α i} (hl : ∀ i, l i < m i) (hu : ∀ i, m i < u i) :
    2 * Fintype.card ι ≤ (range fun p : (∀ i, α i) × ∀ i, α i ↦ Icc p.1 p.2).vcDimSet := by
  classical
  let p (q : ι ⊕ ι) : ∀ i, α i :=
    q.elim (fun i ↦ Function.update m i (l i)) fun i ↦ Function.update m i (u i)
  have hpl (i j : ι) : p (.inl i) j = if j = i then l j else m j := by
    rcases eq_or_ne j i with rfl | h <;> simp [p, *]
  have hpu (i j : ι) : p (.inr i) j = if j = i then u j else m j := by
    rcases eq_or_ne j i with rfl | h <;> simp [p, *]
  have hp : Function.Injective p := by
    rintro (i | i) (j | j) h <;> have h' := congrFun h i <;>
      simp only [hpl, hpu, ite_true] at h' <;> split_ifs at h' with hij
    · rw [hij]
    · exact absurd h' (hl i).ne
    · exact absurd h' ((hl i).trans (hu i)).ne
    · exact absurd h' (hl i).ne
    · exact absurd h' ((hl i).trans (hu i)).ne'
    · exact absurd h' (hu i).ne'
    · rw [hij]
    · exact absurd h' (hu i).ne'
  have hcard : ((Finset.univ.map ⟨p, hp⟩).card : ℕ∞) = 2 * Fintype.card ι := by
    simp [two_mul]
  rw [← hcard]
  refine card_le_vcDimSet fun v _ ↦ ⟨_, ⟨(fun i ↦ if p (.inl i) ∈ v then l i else m i,
    fun i ↦ if p (.inr i) ∈ v then u i else m i), rfl⟩, fun x hx ↦ ?_⟩
  obtain ⟨q | q, -, rfl⟩ := Finset.mem_map.1 hx
  · refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · by_contra hv
      have h1 := h.1 q
      simp only [Function.Embedding.coeFn_mk, hpl, ite_true] at h1 hv
      rw [ite_eq_right hv] at h1
      exact h1.not_gt (hl q)
    all_goals
      simp only [Function.Embedding.coeFn_mk, hpl] at h ⊢
      split_ifs <;> simp_all [(hl _).le, (hu _).le, ((hl _).trans (hu _)).le]
  · refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · by_contra hv
      have h1 := h.2 q
      simp only [Function.Embedding.coeFn_mk, hpu, ite_true] at h1 hv
      rw [ite_eq_right hv] at h1
      exact h1.not_gt (hu q)
    all_goals
      simp only [Function.Embedding.coeFn_mk, hpu] at h ⊢
      split_ifs <;> simp_all [(hl _).le, (hu _).le, ((hl _).trans (hu _)).le]

/-- **The boxes in a product of `d` nontrivial densely ordered linear orders have VC dimension
`2 d`** (van Handel, Example 7.14, for `d = 2`). -/
theorem vcDimSet_range_Icc_pi [∀ i, Nontrivial (α i)] [∀ i, DenselyOrdered (α i)] :
    (range fun p : (∀ i, α i) × ∀ i, α i ↦ Icc p.1 p.2).vcDimSet = 2 * Fintype.card ι := by
  have h (i : ι) : ∃ l m u : α i, l < m ∧ m < u := by
    obtain ⟨l, u, hlu⟩ := exists_pair_lt (α i)
    obtain ⟨m, hm⟩ := exists_between hlu
    exact ⟨l, m, u, hm⟩
  choose l m u hl hu using h
  exact vcDimSet_range_Icc_pi_le.antisymm (le_vcDimSet_range_Icc_pi hl hu)

end Set
