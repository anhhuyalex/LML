/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.IntegerVectorCount
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lattice points of the `ℓ¹` ball

There are at most `2 ^ n * choose (N + n) n` integer vectors with `n` entries whose absolute values
sum to at most `N`: the absolute values are a composition of a number at most `N`, and there are
`2 ^ n` choices of signs.

## Main results

* `Finset.card_le_two_pow_mul_choose_of_sum_natAbs_le`
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- A set of vectors of natural numbers with sums at most `N` is at most as large as the set of all
of them. -/
private lemma card_le_choose_of_sum_le {S : Finset (ι → ℕ)} (hS : ∀ m ∈ S, ∑ i, m i ≤ N) :
    #S ≤ (N + Fintype.card ι).choose (Fintype.card ι) := by
  classical
  refine (card_le_card (t := (range (N + 1)).biUnion (piAntidiag univ)) fun m hm => ?_).trans_eq ?_
  · simpa [mem_piAntidiag] using hS m hm
  · rw [card_biUnion_range_succ_piAntidiag, ← Nat.choose_symm_add, Nat.add_comm (Fintype.card ι)]

/-- **Lattice points of the `ℓ¹` ball**: at most `2 ^ n * choose (N + n) n` vectors in `ℤ ^ n`
have `∑ |h i| ≤ N`. -/
theorem card_le_two_pow_mul_choose_of_sum_natAbs_le {S : Finset (ι → ℤ)}
    (hS : ∀ h ∈ S, ∑ i, (h i).natAbs ≤ N) :
    #S ≤ 2 ^ Fintype.card ι * (N + Fintype.card ι).choose (Fintype.card ι) := by
  classical
  let split (h : ι → ℤ) : (ι → Bool) × (ι → ℕ) :=
    (fun i => decide (0 ≤ h i), fun i => (h i).natAbs)
  have hinj : Set.InjOn split S := fun h _ h' _ he => by
    funext i
    have h1 := congrFun (congrArg Prod.fst he) i
    have h2 := congrFun (congrArg Prod.snd he) i
    simp only [split, decide_eq_decide] at h1 h2
    omega
  set T : Finset ((ι → Bool) × (ι → ℕ)) := univ ×ˢ S.image fun h => (split h).2 with hT
  have hmaps : Set.MapsTo split S T := fun h hh =>
    mem_product.2 ⟨mem_univ _, mem_image_of_mem _ hh⟩
  refine (card_le_card_of_injOn split hmaps hinj).trans ?_
  rw [hT, card_product, card_univ]
  rw [Fintype.card_fun, Fintype.card_bool]
  refine Nat.mul_le_mul_left _ (card_le_choose_of_sum_le fun m hm => ?_)
  obtain ⟨h, hh, rfl⟩ := mem_image.1 hm
  exact hS h hh

end Finset
