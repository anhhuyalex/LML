/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring

/-!
# Products over the blocks of a family of pairwise disjoint finite sets

* `Finset.prod_mul_prod_add_mul_eq_sum_powerset`: `(∏ η) ∏ (u + c η)` expanded over subsets `S` of
  the blocks, in any commutative semiring.
* `Finset.prod_comp_eq_prod_prod_of_range_eq`: a product along an injective relabelling `w` whose
  range is the union of some blocks is the double product over those blocks.
* `Finset.prod_biUnion_sdiff_pow`: the product of `g ^ n` over the labels outside some blocks.
* `Finset.card_biUnion_sdiff_of_forall_card_eq`: the number of those labels when every block has
  `k` elements.

First written for the block expansion (1.347) in Hanen's theorem
(`SpinGlasses/Talagrand/Hanen/SKHanenRectFull.lean`).
-/

@[expose] public section

open scoped BigOperators

namespace Finset

variable {L : Type*}

/-- **Expansion over subsets of the blocks.** For block weights `η B`, `u B` and a constant `c` in
a commutative semiring, `(∏ η B) * ∏ (u B + c η B)` is the sum over subsets `S` of the blocks of
`c^{|blocks| - |S|} * ∏_{S} η u * ∏_{blocks \ S} η²`. -/
theorem prod_mul_prod_add_mul_eq_sum_powerset {R : Type*} [CommSemiring R] [DecidableEq L]
    (parts : Finset (Finset L)) (u η : Finset L → R) (c : R) :
    (∏ B ∈ parts, η B) * ∏ B ∈ parts, (u B + c * η B) =
      ∑ S ∈ parts.powerset, c ^ (parts.card - S.card) *
        ((∏ B ∈ S, (η B * u B)) * ∏ B ∈ parts \ S, η B ^ 2) := by
  rw [Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hsub : S ⊆ parts := Finset.mem_powerset.1 hS
  have h1 : ∏ B ∈ parts, η B = (∏ B ∈ S, η B) * ∏ B ∈ parts \ S, η B := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  have h2 : ∏ B ∈ parts \ S, (c * η B) = c ^ (parts.card - S.card) * ∏ B ∈ parts \ S, η B := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_sdiff_of_subset hsub]
  rw [h1, h2, Finset.prod_mul_distrib]
  simp only [sq, Finset.prod_mul_distrib]
  ring

/-- A product along an injective relabelling `w : ι → L` whose range is the union of the blocks in
`S` (pairwise disjoint) is the double product over the blocks of `S`. -/
theorem prod_comp_eq_prod_prod_of_range_eq {M ι : Type*} [CommMonoid M] [Fintype ι]
    (S : Finset (Finset L)) (hdisj : (S : Set (Finset L)).PairwiseDisjoint id) (w : ι → L)
    (hwinj : Function.Injective w) (hwrange : ∀ a, a ∈ Set.range w ↔ ∃ B ∈ S, a ∈ B)
    (g : L → M) :
    ∏ k, g (w k) = ∏ B ∈ S, ∏ v ∈ B, g v := by
  classical
  have himg : (Finset.univ : Finset ι).image w = S.biUnion id := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
    exact hwrange a
  rw [← Finset.prod_image (f := g) (fun a _ b _ h => hwinj h), himg, Finset.prod_biUnion hdisj]
  rfl

/-- The product of `g ^ n` over the labels covered by the blocks of `parts \ S` (pairwise
disjoint) is the product over those blocks of `(∏_B g) ^ n`. -/
theorem prod_biUnion_sdiff_pow {M : Type*} [CommMonoid M] [DecidableEq L]
    (parts S : Finset (Finset L)) (hdisj : (parts : Set (Finset L)).PairwiseDisjoint id)
    (g : L → M) (n : ℕ) :
    ∏ v ∈ (parts \ S).biUnion id, g v ^ n = ∏ B ∈ parts \ S, (∏ v ∈ B, g v) ^ n := by
  rw [Finset.prod_biUnion (hdisj.subset (by simp))]
  exact Finset.prod_congr rfl fun B _ => by rw [Finset.prod_pow]; rfl

/-- If every block of a pairwise disjoint family has `k` elements, the blocks outside `S ⊆ parts`
cover `k * (|parts| - |S|)` labels. -/
theorem card_biUnion_sdiff_of_forall_card_eq [DecidableEq L] {k : ℕ}
    (parts S : Finset (Finset L)) (hdisj : (parts : Set (Finset L)).PairwiseDisjoint id)
    (hcard : ∀ B ∈ parts, B.card = k) (hS : S ⊆ parts) :
    ((parts \ S).biUnion id).card = k * (parts.card - S.card) := by
  rw [Finset.card_biUnion (hdisj.subset (by simp))]
  have h2 : ∑ u ∈ parts \ S, (id u).card = ∑ _u ∈ parts \ S, k :=
    Finset.sum_congr rfl (fun B hB => hcard B (Finset.mem_sdiff.1 hB).1)
  rw [h2]
  simp [Finset.card_sdiff_of_subset hS, mul_comm]

end Finset
