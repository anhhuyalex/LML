/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.PairingCardinality
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LeanMachineLearning.Optimization.Renormalization.FinpartitionPairing

/-!
# The configuration model: loops and double edges

Take a finite set `H` of half-edges and a map `vert : H → V` to vertices, and pair the half-edges
uniformly at random (`Finpartition.Pairing`). A block of the pairing is a *loop* if both of its
half-edges sit at the same vertex.  By the first moment formula
`Finpartition.Pairing.card_sub_one_mul_sum_sum_parts`, the mean number of loops is
`(∑_v C(d_v, 2)) / (|H| - 1)`, with `d_v` the number of half-edges at `v`.

The same method gives the mean number of double edges, from the second factorial moment
`Finpartition.Pairing.card_sub_one_mul_card_sub_three_mul_sum_offDiag_parts`.

## Main results

* `Finset.card_filter_powersetCard_two_eq_sum_choose`: the pairs inside one fiber of `vert` are
  counted by `∑_v C(d_v, 2)`;
* `Finpartition.Pairing.card_sub_one_mul_sum_card_loops`: the mean number of loops;
* `Finset.card_filter_disjoint_image_eq_two`: the ordered pairs of parallel edges are counted by
  `∑_{|S| = 2} ∏_{x ∈ S} d_x (d_x - 1)`;
* `Finpartition.Pairing.card_sub_one_mul_card_sub_three_mul_sum_card_parallel`: the mean number of
  double edges, and its `d`-regular form `…_of_regular`.
-/

@[expose] public section

open Finset

section

variable {H V : Type*} [DecidableEq H] [DecidableEq V]

/-- A two-element set of half-edges whose image under `vert` is the pair `{x, y}` of distinct
vertices consists of one half-edge at `x` and one at `y`. -/
theorem exists_eq_pair_of_image_eq_pair {vert : H → V} {B : Finset H} (hB : #B = 2) {x y : V}
    (hxy : x ≠ y) (h : B.image vert = {x, y}) :
    ∃ a b, vert a = x ∧ vert b = y ∧ B = {a, b} := by
  obtain ⟨u, v, -, rfl⟩ := card_eq_two.1 hB
  rw [image_insert, image_singleton] at h
  have hu : vert u ∈ ({x, y} : Finset V) := by rw [← h]; simp
  have hv : vert v ∈ ({x, y} : Finset V) := by rw [← h]; simp
  have hx : x ∈ ({vert u, vert v} : Finset V) := by rw [h]; simp
  have hy : y ∈ ({vert u, vert v} : Finset V) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exfalso
    have : y = x := by simpa [hu, hv] using hy
    exact hxy this.symm
  · exact ⟨u, v, hu, hv, rfl⟩
  · exact ⟨v, u, hv, hu, pair_comm u v⟩
  · exfalso
    have : x = y := by simpa [hu, hv] using hx
    exact hxy this

omit [DecidableEq V] in
/-- Two half-edges at `x` and `y` are determined by the pair they form, when `x ≠ y`. -/
theorem eq_of_pair_eq_of_vert {vert : H → V} {x y : V} (hxy : x ≠ y) {a b c d : H}
    (ha : vert a = x) (hb : vert b = y) (hc : vert c = x) (hd : vert d = y)
    (h : ({a, b} : Finset H) = {c, d}) : a = c ∧ b = d := by
  have h1 : a ∈ ({c, d} : Finset H) := by rw [← h]; simp
  have h2 : b ∈ ({c, d} : Finset H) := by rw [← h]; simp
  simp only [mem_insert, mem_singleton] at h1 h2
  refine ⟨h1.resolve_right fun h => hxy ?_, h2.resolve_left fun h => hxy ?_⟩
  · rw [← ha, h, hd]
  · rw [← hc, ← h, hb]

end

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

omit [Fintype V] in
/-- **Ordered pairs of parallel edges between two given vertices**: the ordered pairs of disjoint
two-element sets of half-edges, both joining the vertices `x ≠ y`, number
`d_x (d_x - 1) d_y (d_y - 1)`, where `d_v` is the number of half-edges at `v`. -/
theorem card_filter_disjoint_image_eq_pair (vert : H → V) {x y : V} (hxy : x ≠ y) :
    #{p ∈ (powersetCard 2 (univ : Finset H)).offDiag | Disjoint p.1 p.2 ∧
        p.1.image vert = {x, y} ∧ p.2.image vert = {x, y}} =
      #{h | vert h = x} * (#{h | vert h = x} - 1) *
        (#{h | vert h = y} * (#{h | vert h = y} - 1)) := by
  have hne {a b : H} (ha : vert a = x) (hb : vert b = y) : a ≠ b := fun h =>
    hxy (by rw [← ha, ← hb, h])
  have hdisj {a b a' b' : H} (ha : vert a = x) (hb : vert b = y) (ha' : vert a' = x)
      (hb' : vert b' = y) : Disjoint ({a, b} : Finset H) {a', b'} ↔ a ≠ a' ∧ b ≠ b' := by
    rw [disjoint_left]
    constructor
    · intro h
      exact ⟨fun h' => h (a := a) (by simp) (by simp [h']),
        fun h' => h (a := b) (by simp) (by simp [h'])⟩
    · rintro ⟨h1, h2⟩ z hz hz'
      simp only [mem_insert, mem_singleton] at hz hz'
      rcases hz with hz | hz <;> rcases hz' with hz' | hz'
      · exact h1 (hz.symm.trans hz')
      · exact hxy (by rw [← ha, ← hz, hz', hb'])
      · exact hxy (by rw [← ha', ← hz', hz, hb])
      · exact h2 (hz.symm.trans hz')
  simp only [Nat.mul_sub_one]
  rw [← offDiag_card, ← offDiag_card, ← card_product]
  refine Eq.symm <| card_bij (fun q _ => ((insert (Prod.fst q.1) {Prod.fst q.2} : Finset H),
      (insert (Prod.snd q.1) {Prod.snd q.2} : Finset H)))
    ?_ ?_ ?_
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hq
    simp only [mem_product, mem_offDiag, mem_filter, mem_univ, true_and] at hq
    obtain ⟨⟨ha, ha', haa'⟩, ⟨hb, hb', hbb'⟩⟩ := hq
    have hd := (hdisj ha hb ha' hb').2 ⟨haa', hbb'⟩
    simp only [mem_filter, mem_offDiag, mem_powersetCard, subset_univ, true_and, image_insert,
      image_singleton, ha, hb, ha', hb', card_pair (hne ha hb), card_pair (hne ha' hb'), hd,
      and_true]
    intro h
    rw [h, disjoint_self] at hd
    simp at hd
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hq ⟨⟨c, c'⟩, ⟨d, d'⟩⟩ hq' h
    simp only [mem_product, mem_offDiag, mem_filter, mem_univ, true_and] at hq hq'
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨⟨ha, ha', -⟩, ⟨hb, hb', -⟩⟩ := hq
    obtain ⟨⟨hc, hc', -⟩, ⟨hd, hd', -⟩⟩ := hq'
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_vert hxy ha hb hc hd h.1
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_vert hxy ha' hb' hc' hd' h.2
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨B, B'⟩ hp
    simp only [mem_filter, mem_offDiag, mem_powersetCard, subset_univ, true_and] at hp
    obtain ⟨⟨hB, hB', -⟩, hd, h1, h2⟩ := hp
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_pair_of_image_eq_pair hB hxy h1
    obtain ⟨a', b', ha', hb', rfl⟩ := exists_eq_pair_of_image_eq_pair hB' hxy h2
    obtain ⟨haa', hbb'⟩ := (hdisj ha hb ha' hb').1 hd
    exact ⟨((a, a'), (b, b')), by simp [haa', hbb', ha, hb, ha', hb'], rfl⟩

/-- **Ordered pairs of parallel edges**: the ordered pairs of disjoint two-element sets of
half-edges that join the same two distinct vertices number
`∑_{x < y} d_x (d_x - 1) d_y (d_y - 1)`,
that is `∑_{S, |S| = 2} ∏_{x ∈ S} d_x (d_x - 1)`. -/
theorem card_filter_disjoint_image_eq_two (vert : H → V) :
    #{p ∈ (powersetCard 2 (univ : Finset H)).offDiag | Disjoint p.1 p.2 ∧
        #(p.1.image vert) = 2 ∧ p.1.image vert = p.2.image vert} =
      ∑ S ∈ powersetCard 2 (univ : Finset V),
        ∏ x ∈ S, #{h | vert h = x} * (#{h | vert h = x} - 1) := by
  rw [card_eq_sum_card_fiberwise (f := fun p => p.1.image vert)
    (t := powersetCard 2 (univ : Finset V))
    fun p hp => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hp).2.2.1⟩]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
  rw [prod_pair hxy, ← card_filter_disjoint_image_eq_pair vert hxy, filter_filter]
  refine congrArg card (filter_congr fun p _ => ?_)
  constructor
  · rintro ⟨⟨hd, -, h12⟩, h1⟩
    exact ⟨hd, h1, h12 ▸ h1⟩
  · rintro ⟨hd, h1, h2⟩
    exact ⟨⟨hd, h1 ▸ card_pair hxy, h1.trans h2.symm⟩, h1⟩

end Finset

namespace Finpartition.Pairing

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V]

/-- **The mean number of loops of the configuration model**: for a uniform pairing of the
half-edges `H`, with `vert : H → V` the vertex of a half-edge, a block is a loop if its two
half-edges are at the same vertex, and
`(|H| - 1) · ∑_P #loops(P) = #pairings · ∑_v C(d_v, 2)`. -/
theorem card_sub_one_mul_sum_card_loops (vert : H → V) :
    (Fintype.card H - 1) * ∑ P : Pairing (univ : Finset H),
        #{B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} =
      Fintype.card (Pairing (univ : Finset H)) * ∑ v, (#{h | vert h = v}).choose 2 := by
  have h := card_sub_one_mul_sum_sum_parts (R := ℕ) (univ : Finset H)
    fun B => if ∃ v, ∀ h ∈ B, vert h = v then 1 else 0
  simp only [card_univ, sum_boole, Nat.cast_id] at h
  rw [h, ← card_filter_powersetCard_two_eq_sum_choose]

/-- **The mean number of double edges of the configuration model**: for a uniform pairing of the
half-edges `H`, call two distinct blocks *parallel* if both join the same two distinct vertices.
Counting ordered pairs of parallel blocks (so each double edge counts twice),
`(|H| - 1) (|H| - 3) · ∑_P #{parallel (B, B') in P}
  = #pairings · ∑_{|S| = 2} ∏_{x ∈ S} d_x (d_x - 1)`. -/
theorem card_sub_one_mul_card_sub_three_mul_sum_card_parallel (vert : H → V) :
    ((Fintype.card H - 1) * (Fintype.card H - 3)) * ∑ P : Pairing (univ : Finset H),
        #{p ∈ P.val.parts.offDiag | #(p.1.image vert) = 2 ∧ p.1.image vert = p.2.image vert} =
      Fintype.card (Pairing (univ : Finset H)) * ∑ S ∈ powersetCard 2 (univ : Finset V),
        ∏ x ∈ S, #{h | vert h = x} * (#{h | vert h = x} - 1) := by
  have h := card_sub_one_mul_card_sub_three_mul_sum_offDiag_parts (R := ℕ) (univ : Finset H)
    fun B B' => if #(B.image vert) = 2 ∧ B.image vert = B'.image vert then 1 else 0
  simp only [card_univ, sum_boole, Nat.cast_id] at h
  rw [h, ← card_filter_disjoint_image_eq_two vert, filter_filter]

/-- **Regular case, loops**: if every vertex carries `d` half-edges, the mean number of loops is
`|V| C(d, 2) / (|H| - 1)`. -/
theorem card_sub_one_mul_sum_card_loops_of_regular (vert : H → V) {d : ℕ}
    (hd : ∀ v, #{h | vert h = v} = d) :
    (Fintype.card H - 1) * ∑ P : Pairing (univ : Finset H),
        #{B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} =
      Fintype.card (Pairing (univ : Finset H)) * (Fintype.card V * d.choose 2) := by
  simp [card_sub_one_mul_sum_card_loops, hd]

/-- **Regular case, double edges**: if every vertex carries `d` half-edges, then
`(|H| - 1) (|H| - 3) · ∑_P #{parallel (B, B') in P} = #pairings · C(|V|, 2) (d (d - 1))²`. -/
theorem card_sub_one_mul_card_sub_three_mul_sum_card_parallel_of_regular (vert : H → V) {d : ℕ}
    (hd : ∀ v, #{h | vert h = v} = d) :
    ((Fintype.card H - 1) * (Fintype.card H - 3)) * ∑ P : Pairing (univ : Finset H),
        #{p ∈ P.val.parts.offDiag | #(p.1.image vert) = 2 ∧ p.1.image vert = p.2.image vert} =
      Fintype.card (Pairing (univ : Finset H)) *
        ((Fintype.card V).choose 2 * (d * (d - 1)) ^ 2) := by
  rw [card_sub_one_mul_card_sub_three_mul_sum_card_parallel]
  congr 1
  have hprod : ∀ S ∈ powersetCard 2 (univ : Finset V),
      ∏ x ∈ S, #{h | vert h = x} * (#{h | vert h = x} - 1) = (d * (d - 1)) ^ 2 := fun S hS => by
    simp only [hd, prod_const, (mem_powersetCard.1 hS).2]
  rw [sum_const_nat hprod, card_powersetCard, card_univ]

end Finpartition.Pairing
