/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.PairingCardinality
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The configuration model: loops

Take a finite set `H` of half-edges and a map `vert : H → V` to vertices, and pair the half-edges
uniformly at random (`Finpartition.Pairing`). A block of the pairing is a *loop* if both of its
half-edges sit at the same vertex.  By the first moment formula
`Finpartition.Pairing.card_sub_one_mul_sum_sum_parts`, the mean number of loops is
`(∑_v C(d_v, 2)) / (|H| - 1)`, with `d_v` the number of half-edges at `v`.

## Main results

* `Finset.card_filter_powersetCard_two_eq_sum_choose`: the pairs inside one fiber of `vert` are
  counted by `∑_v C(d_v, 2)`;
* `Finpartition.Pairing.card_sub_one_mul_sum_card_loops`: the mean number of loops.
-/

@[expose] public section

open Finset

namespace Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V]

/-- The two-element subsets of `H` lying inside one fiber of `vert` are counted fiber by fiber:
`#{B | |B| = 2, ∃ v, B ⊆ vert⁻¹ v} = ∑_v C(#vert⁻¹ v, 2)`. -/
theorem card_filter_powersetCard_two_eq_sum_choose (vert : H → V) :
    #{B ∈ powersetCard 2 (univ : Finset H) | ∃ v, ∀ h ∈ B, vert h = v} =
      ∑ v, (#{h | vert h = v}).choose 2 := by
  have hset : {B ∈ powersetCard 2 (univ : Finset H) | ∃ v, ∀ h ∈ B, vert h = v} =
      univ.biUnion fun v => powersetCard 2 {h | vert h = v} := by
    ext B
    simp only [mem_filter, mem_powersetCard, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h2⟩, v, hv⟩
      exact ⟨v, fun h hh => by simp [hv h hh], h2⟩
    · rintro ⟨v, hsub, h2⟩
      exact ⟨⟨subset_univ _, h2⟩, v, fun h hh => by simpa using hsub hh⟩
  rw [hset, card_biUnion]
  · exact sum_congr rfl fun v _ => card_powersetCard _ _
  · intro v _ w _ hvw
    refine disjoint_left.2 fun B hv hw => hvw ?_
    obtain ⟨h, hh⟩ := card_pos.1 (by rw [(mem_powersetCard.1 hv).2]; omega : 0 < #B)
    exact ((mem_filter.1 ((mem_powersetCard.1 hv).1 hh)).2).symm.trans
      (mem_filter.1 ((mem_powersetCard.1 hw).1 hh)).2

end Finset

namespace Finpartition.Pairing

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V]

/-- **The mean number of loops of the configuration model**: for a uniform pairing of the
half-edges `H`, with `vert : H → V` the vertex of a half-edge, a block is a loop if its two
half-edges are at the same vertex, and
`(|H| - 1) · ∑_P #loops(P) = #pairings · ∑_v C(d_v, 2)`. -/
theorem card_sub_one_mul_sum_card_loops (vert : H → V) :
    (Fintype.card H - 1) * ∑ P : Pairing (univ : Finset H),
        #{B ∈ P.1.parts | ∃ v, ∀ h ∈ B, vert h = v} =
      Fintype.card (Pairing (univ : Finset H)) * ∑ v, (#{h | vert h = v}).choose 2 := by
  have h := card_sub_one_mul_sum_sum_parts (R := ℕ) (univ : Finset H)
    fun B => if ∃ v, ∀ h ∈ B, vert h = v then 1 else 0
  simp only [card_univ, sum_boole, Nat.cast_id] at h
  rw [h, ← card_filter_powersetCard_two_eq_sum_choose]

end Finpartition.Pairing
