/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.PairingBlocks
public import LeanMachineLearning.Optimization.Renormalization.PairingWick
import LeanMachineLearning.Optimization.Renormalization.PairingCardinality

/-!
# Restricting a pairing to a subset of its blocks

A subset `S` of the blocks of a pairing `P` of a finite set covers `2 |S|` elements. This
module relabels those elements by `Fin (2 |S|)`, so that statements proved for pairings of
`Fin (2 m)` apply to `S`: there is an injective relabelling `w : Fin (2 |S|) → α` onto the
elements covered by `S` and a pairing `Q` of `Fin (2 |S|)` such that, for every kernel `C`, the
block product of `Q` for the pulled-back kernel is the product of the block weights
over `S`.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace Renormalization

variable {α : Type*} [DecidableEq α]

/-- **Relabelling a subset of the blocks of a pairing.** See the module docstring. -/
theorem exists_relabel_pairing_subset {s : Finset α} (P : Finpartition.Pairing s)
    (S : Finset (Finset α)) (hS : S ⊆ P.val.parts) :
    ∃ (w : Fin (2 * S.card) → α) (Q : Finpartition.Pairing (univ : Finset (Fin (2 * S.card)))),
      Function.Injective w ∧ (∀ a, a ∈ Set.range w ↔ ∃ B ∈ S, a ∈ B) ∧
      ∀ C : α → α → ℝ,
        Q.val.blockProduct (pairWeight fun a b => C (w a) (w b)) = ∏ B ∈ S, pairWeight C B := by
  have hcard : (S.biUnion id).card = 2 * S.card := by
    calc (S.biUnion id).card = ∑ B ∈ S, B.card :=
          card_biUnion fun B hB B' hB' h => P.val.disjoint (hS hB) (hS hB') h
      _ = ∑ _B ∈ S, 2 := sum_congr rfl fun B hB => P.property B (hS hB)
      _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
  let w : Fin (2 * S.card) ↪ α :=
    (equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hw (a : α) : a ∈ Set.range w ↔ ∃ B ∈ S, a ∈ B := by
    constructor
    · rintro ⟨k, rfl⟩
      exact mem_biUnion.1 ((equivFinOfCardEq hcard).symm k).property
    · intro ha
      exact ⟨equivFinOfCardEq hcard ⟨a, by simpa using ha⟩, by simp [w]⟩
  -- The block `B` is relabelled by its preimage under `w`.
  let b (B : S) : Finset (Fin (2 * S.card)) := B.val.preimage w w.injective.injOn
  have hb (B : S) : (b B).map w = B.val := by
    ext a
    simp only [b, mem_map, mem_preimage]
    refine ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun ha => ?_⟩
    obtain ⟨k, rfl⟩ := (hw a).2 ⟨B, B.property, ha⟩
    exact ⟨k, ha, rfl⟩
  obtain ⟨Pe, hPe, -⟩ := Finpartition.existsUnique_pairing_ordering univ b
    (fun B => by rw [← card_map w, hb, P.property B (hS B.property)])
    (fun B B' h => (disjoint_map w).1 <| by
      rw [hb, hb]
      exact P.val.disjoint (hS B.property) (hS B'.property) fun h' => h (Subtype.ext h'))
    (by
      ext k
      obtain ⟨B, hB, hk⟩ := (hw (w k)).1 ⟨k, rfl⟩
      simpa [b] using ⟨B, hB, hk⟩)
  refine ⟨w, Pe.1, w.injective, hw, fun C => ?_⟩
  rw [← Pe.1.prod_equiv_eq_blockProduct Pe.2, ← prod_coe_sort S]
  exact prod_congr rfl fun B _ => by rw [hPe, ← pairWeight_map, hb]

end Renormalization
