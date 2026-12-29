/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Logic.Equiv.Fin.Rotate
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelCycles
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.LocallyTreeLike
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import LeanMachineLearning.Optimization.Renormalization.PairingCardinality

/-!
# The configuration model: the graph of a pairing

A pairing `P` of the half-edges `H`, with the vertex map `vert : H → V`, joins the vertices
`vert a` and `vert b` for every block `{a, b}` of `P`.  Loops and multiple edges are forgotten:
the graph of the pairing is the simple graph on `V` whose edges are the pairs of distinct vertices
carrying the two half-edges of a block.

## Main results

* `Finpartition.Pairing.graph`: the simple graph of a pairing;
* `Finpartition.Pairing.exists_mem_rootedCycles_of_adj`: a closed chain of `k ≥ 3` distinct
  vertices, each adjacent to the next, is the vertex sequence of a rooted directed cycle skeleton
  `q ∈ rootedCycles vert k` whose blocks all lie in `P`;
* `Finpartition.Pairing.exists_mem_rootedCycles_of_isCycle`: the same for a cycle of the graph, of
  length `p.length`.

Together with `prod_mul_sum_card_filter_blocks_subset_parts` this bounds the probability that the
graph of a uniform pairing contains a cycle by the mean number of rooted cycle skeletons.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Two unordered pairs are equal when their elements agree in one of the two orders. -/
theorem Finset.pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff]

namespace Finpartition.Pairing

variable {H V : Type*} [Fintype H] [DecidableEq H]

/-- **The graph of a pairing**: the simple graph on the vertices `V` of the configuration model
in which `u ≠ v` are adjacent when some block of the pairing `P` carries a half-edge at `u` and a
half-edge at `v`. -/
def graph (vert : H → V) (P : Pairing (univ : Finset H)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ B ∈ P.val.parts, (∃ h ∈ B, vert h = u) ∧ ∃ h ∈ B, vert h = v
  symm := ⟨fun _ _ ⟨hne, B, hB, hu, hv⟩ => ⟨hne.symm, B, hB, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [DecidableEq V]

instance (vert : H → V) (P : Pairing (univ : Finset H)) : DecidableRel (graph vert P).Adj :=
  fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ B ∈ P.val.parts, (∃ h ∈ B, vert h = u) ∧ ∃ h ∈ B, vert h = v))

section Degree

variable [Fintype V] (vert : H → V) (P : Pairing (univ : Finset H))

/-- **The degree of a vertex** in the graph of a pairing is at most its number of half-edges. -/
theorem degree_graph_le (v : V) : (graph vert P).degree v ≤ #{h | vert h = v} := by
  let p (h : H) : H := P.partner (mem_univ h)
  have hpP (h : H) : {h, p h} ∈ P.val.parts := P.partner_mem_parts (mem_univ h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card (t := (univ.filter fun h => vert h = v).image fun h => vert (p h))
    fun u hu => ?_).trans card_image_le
  obtain ⟨hne, B, hB, ⟨x, hx, hxv⟩, y, hy, hyu⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
  have hxy : x ≠ y := fun h => hne (by rw [← hxv, ← hyu, h])
  have hBp : B = {x, p x} := P.val.eq_of_mem_parts hB (hpP x) hx (mem_insert_self _ _)
  refine mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hxv⟩, ?_⟩
  have hy' : y ∈ ({x, p x} : Finset H) := hBp ▸ hy
  rcases mem_insert.1 hy' with h | h
  · exact absurd h.symm hxy
  · rw [← mem_singleton.1 h, hyu]

/-- **Only loops and double edges lower a degree**: the vertices whose degree in the graph of `P` is
smaller than their number of half-edges number at most the loops of `P` plus twice its ordered
pairs of parallel blocks. -/
theorem card_filter_degree_graph_lt_le :
    #{v | (graph vert P).degree v < #{h | vert h = v}} ≤
      #{B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} +
        2 * #{p ∈ P.val.parts.offDiag | #(p.1.image vert) = 2 ∧
          p.1.image vert = p.2.image vert} := by
  set loops := {B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} with hloops
  set par := {p ∈ P.val.parts.offDiag | #(p.1.image vert) = 2 ∧
    p.1.image vert = p.2.image vert} with hpar
  have hsub : ({v | (graph vert P).degree v < #{h | vert h = v}} : Finset V) ⊆
      (loops.biUnion fun B => B.image vert) ∪ par.biUnion fun p => p.1.image vert := by
    intro v hv
    by_contra hc
    rw [mem_union, not_or, mem_biUnion, mem_biUnion] at hc
    obtain ⟨hl, hp2⟩ := hc
    refine absurd (mem_filter.1 hv).2 (not_lt.2 ?_)
    let p (h : H) : H := P.partner (mem_univ h)
    have hpP (h : H) : {h, p h} ∈ P.val.parts := P.partner_mem_parts (mem_univ h)
    -- without a loop at `v` the partners of the half-edges at `v` sit elsewhere
    have hne (h : H) (hv : vert h = v) : vert (p h) ≠ v := fun hph => by
      refine hl ⟨{h, p h}, mem_filter.2 ⟨hpP h, v, fun x hx => ?_⟩,
        mem_image.2 ⟨h, mem_insert_self _ _, hv⟩⟩
      rcases mem_insert.1 hx with rfl | hx
      exacts [hv, mem_singleton.1 hx ▸ hph]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn (fun h => vert (p h)) (fun h hh => ?_) fun h hh h' hh' heq => ?_
    · have hhv : vert h = v := (mem_filter.1 hh).2
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨(hne h hhv).symm, {h, p h}, hpP h,
        ⟨h, mem_insert_self _ _, hhv⟩, p h, by simp, rfl⟩
    have hhv : vert h = v := (mem_filter.1 hh).2
    have hhv' : vert h' = v := (mem_filter.1 hh').2
    have heq' : vert (p h) = vert (p h') := heq
    by_cases hB : ({h, p h} : Finset H) = {h', p h'}
    · have : h' ∈ ({h, p h} : Finset H) := hB ▸ mem_insert_self _ _
      rcases mem_insert.1 this with h1 | h1
      · exact h1.symm
      · exact absurd (mem_singleton.1 h1 ▸ hhv') (hne h hhv)
    -- two different blocks from `v` to the same vertex are parallel
    refine absurd ?_ hp2
    have himg : ({h, p h} : Finset H).image vert = {v, vert (p h)} := by
      rw [image_insert, image_singleton, hhv]
    have himg' : ({h', p h'} : Finset H).image vert = {v, vert (p h)} := by
      rw [image_insert, image_singleton, hhv', ← heq']
    refine ⟨({h, p h}, {h', p h'}), mem_filter.2 ⟨mem_offDiag.2 ⟨hpP h, hpP h', hB⟩, ?_, ?_⟩,
      himg ▸ mem_insert_self _ _⟩
    · rw [himg, card_pair (hne h hhv).symm]
    · rw [himg, himg']
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (card_biUnion_le_card_mul _ _ 1 fun B hB => ?_).trans_eq (mul_one _)
    obtain ⟨v, hv⟩ := (mem_filter.1 hB).2
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    rw [hv x hx, hv y hy]
  · rw [mul_comm]
    exact card_biUnion_le_card_mul _ _ 2 fun p hp => (mem_filter.1 hp).2.1.le

end Degree

/-- **A closed chain of distinct adjacent vertices comes from a rooted cycle skeleton**: if
`c : Fin k → V` is injective with `k ≥ 3` and each `c i` is adjacent to `c (i + 1)` in the graph of
the pairing `P`, then some `q ∈ rootedCycles vert k` has vertex sequence `c` and all its blocks
`{a_{i+1}, b_i}` in `P`.

Informal proof: pick a block `B_i = {x_i, y_i}` of `P` with `vert x_i = c i` and
`vert y_i = c (i + 1)`, and set `q i = (y_{i-1}, x_i)`.  Then `vert (q i).1 = vert (q i).2 = c i`,
the blocks `{(q (i+1)).1, (q i).2} = {y_i, x_i} = B_i` lie in `P`, and `y_{i-1} ≠ x_i` since
otherwise `B_{i-1} = B_i` would contain the vertices `c (i-1)`, `c i`, `c (i+1)`, which are three
distinct vertices of a two-element block. -/
theorem exists_mem_rootedCycles_of_adj (vert : H → V) (P : Pairing (univ : Finset H)) {k : ℕ}
    (hk : 3 ≤ k) {c : Fin k → V} (hc : Function.Injective c)
    (hadj : ∀ i, (graph vert P).Adj (c i) (c (finRotate k i))) :
    ∃ q ∈ rootedCycles vert k, (∀ i, vert (q i).1 = c i) ∧
      (univ.image fun i : Fin k => ({(q (finRotate k i)).1, (q i).2} : Finset H)) ⊆
        P.val.parts := by
  set σ := finRotate k with hσ
  have hblock : ∀ i, ∃ B ∈ P.val.parts, ∃ x ∈ B, ∃ y ∈ B, vert x = c i ∧ vert y = c (σ i) :=
    fun i => by
      obtain ⟨-, B, hB, ⟨x, hx, hxv⟩, y, hy, hyv⟩ := hadj i
      exact ⟨B, hB, x, hx, y, hy, hxv, hyv⟩
  choose B hB x hxB y hyB hxv hyv using hblock
  have hxy : ∀ i, x i ≠ y i := fun i h => (hadj i).1 (by rw [← hxv, ← hyv, h])
  have hBxy : ∀ i, B i = {x i, y i} := fun i =>
    (Finset.eq_of_subset_of_card_le (by grind)
      (by rw [P.property _ (hB i), card_pair (hxy i)])).symm
  -- the vertex of the first half-edge of `q i = (y (σ⁻¹ i), x i)`
  have hqv : ∀ i, vert (y (σ.symm i)) = c i := fun i => by simp [hyv]
  refine ⟨fun i => (y (σ.symm i), x i), ?_, hqv, ?_⟩
  · simp only [rootedCycles, mem_filter, mem_univ, true_and]
    refine ⟨fun i => ⟨by rw [hqv, hxv], fun h => ?_⟩, fun i j hij => hc (by rwa [← hqv, ← hqv])⟩
    -- `y j = x (σ j)` forces the blocks `B j` and `B (σ j)` to coincide
    obtain ⟨j, rfl⟩ := σ.surjective i
    simp only [Equiv.symm_apply_apply] at h
    have hBj : B j = B (σ j) := P.val.eq_of_mem_parts (hB j) (hB (σ j)) (hyB j) (h ▸ hxB (σ j))
    have hxj : x j ∈ ({x (σ j), y (σ j)} : Finset H) := by rw [← hBxy, ← hBj]; exact hxB j
    have hne1 : σ j ≠ j := iterate_finRotate_apply_ne one_ne_zero (by omega) j
    have hne2 : σ (σ j) ≠ j := iterate_finRotate_apply_ne two_ne_zero (by omega) j
    rcases mem_insert.1 hxj with h' | h'
    · exact hne1 (hc (by rw [← hxv, ← hxv, h'])).symm
    · exact hne2 (hc (by rw [← hxv, ← hyv, mem_singleton.1 h'])).symm
  · intro Bi hBi
    obtain ⟨i, -, rfl⟩ := mem_image.1 hBi
    simpa [hBxy, Finset.pair_comm] using hB i

/-- **A cycle of the graph of a pairing comes from a rooted cycle skeleton**: a cycle `p` of the
graph of `P` is the vertex sequence `i ↦ p.getVert i` of some `q ∈ rootedCycles vert p.length`
all of whose blocks lie in `P`. -/
theorem exists_mem_rootedCycles_of_isCycle (vert : H → V) (P : Pairing (univ : Finset H)) {u : V}
    {p : (graph vert P).Walk u u} (hp : p.IsCycle) :
    ∃ q ∈ rootedCycles vert p.length, (∀ i, vert (q i).1 = p.getVert i) ∧
      (univ.image fun i : Fin p.length => ({(q (finRotate p.length i)).1, (q i).2} : Finset H)) ⊆
        P.val.parts := by
  refine exists_mem_rootedCycles_of_adj vert P hp.three_le_length
    (c := fun i : Fin p.length => p.getVert i) ?_ fun i => ?_
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn' (Set.mem_Iio.2 i.isLt) (Set.mem_Iio.2 j.isLt) hij)
  · have : NeZero p.length := ⟨(i.pos).ne'⟩
    -- the rotated index reads the next vertex, also at the end of the closed walk
    have hnext : p.getVert (finRotate p.length i : ℕ) = p.getVert (i + 1) := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      rcases (Nat.succ_le_of_lt i.isLt).lt_or_eq with h | h
      · rw [Nat.mod_eq_of_lt h]
      · simp only [show (i : ℕ) + 1 = p.length from h, Nat.mod_self, p.getVert_zero,
          p.getVert_length]
    exact hnext ▸ p.adj_getVert_succ i.isLt

section LocallyTreeLike

/-- **Pairings containing given disjoint blocks**: if some pairing `P` contains the set `β` of
blocks, the pairings containing `β` are at most a fraction `1 / ∏_{j < |β|} (|H| - 2j - 1)` of all
pairings. -/
private theorem card_filter_subset_parts_mul_le (β : Finset (Finset H))
    (P : Pairing (univ : Finset H)) (hP : β ⊆ P.val.parts) :
    #{Q : Pairing (univ : Finset H) | β ⊆ Q.val.parts} *
        ∏ j ∈ range #β, (Fintype.card H - 2 * j - 1) ≤
      Fintype.card (Pairing (univ : Finset H)) := by
  have hdisj : (β : Set (Finset H)).PairwiseDisjoint id :=
    P.val.disjoint.subset (coe_subset.2 hP)
  have h2 : 2 * #β ≤ Fintype.card H := by
    have := card_le_card (show β.biUnion id ⊆ univ from subset_univ _)
    rwa [card_biUnion hdisj, sum_congr rfl (f := fun B => #(id B)) (g := fun _ => 2)
      fun B hB => P.property B (hP hB), sum_const, smul_eq_mul, mul_comm, card_univ] at this
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq
    (show Fintype.card H - 2 * #β ≤ (univ : Finset H).card by simp)
  have hcard : #t + 2 * #β = #(univ : Finset H) := by rw [card_univ]; omega
  have hsub := Pairing.card_subset_parts (s := univ) (t := t) β
    (fun B hB => ⟨subset_univ _, P.property B (hP hB)⟩) hdisj hcard
  have hprod := Pairing.card_eq_prod_mul_card (s := univ) (t := t) #β hcard
  rw [card_univ] at hprod
  rw [← Fintype.card_subtype, hsub, hprod, mul_comm]

omit [DecidableEq V] in
/-- Adjacent vertices in the graph of a pairing are the vertices of the half-edges of a block. -/
private theorem exists_pair_mem_parts_of_adj {vert : H → V} {P : Pairing (univ : Finset H)}
    {u v : V} (h : (graph vert P).Adj u v) :
    ∃ xy : H × H, vert xy.1 = u ∧ vert xy.2 = v ∧ {xy.1, xy.2} ∈ P.val.parts := by
  obtain ⟨hne, B, hB, ⟨x, hx, hxv⟩, y, hy, hyv⟩ := h
  have hxy : x ≠ y := fun h => hne (by rw [← hxv, ← hyv, h])
  have hBxy : {x, y} = B :=
    Finset.eq_of_subset_of_card_le (by grind) (by rw [P.property _ hB, card_pair hxy])
  exact ⟨(x, y), hxv, hyv, hBxy ▸ hB⟩

omit [DecidableEq V] in
/-- Blocks `{x_e, y_e}` joining the ends of the pairs `e ∈ E` lie in at most the fraction
`1 / ∏_{j < |E|} (|H| - 2j - 1)` of the pairings: distinct pairs are joined by distinct blocks. -/
private theorem card_filter_image_pair_subset_parts_mul_le {vert : H → V} {E : Finset (Sym2 V)}
    {f : E → H × H} (hf : ∀ e, s(vert (f e).1, vert (f e).2) = e.val) :
    #{P : Pairing (univ : Finset H) |
        (univ.image fun e => {(f e).1, (f e).2}) ⊆ P.val.parts} *
      ∏ j ∈ range #E, (Fintype.card H - 2 * j - 1) ≤ Fintype.card (Pairing (univ : Finset H)) := by
  rcases ({P : Pairing (univ : Finset H) |
      (univ.image fun e => {(f e).1, (f e).2}) ⊆ P.val.parts} : Finset _).eq_empty_or_nonempty
    with h0 | ⟨P, hP⟩
  · rw [h0, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  have hinj : Function.Injective fun e : E => ({(f e).1, (f e).2} : Finset H) := by
    intro e e' h
    refine Subtype.ext ?_
    rw [← hf e, ← hf e']
    rcases Finset.pair_eq_pair_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  have hcard : #(univ.image fun e : E => ({(f e).1, (f e).2} : Finset H)) = #E := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  rw [← hcard]
  exact card_filter_subset_parts_mul_le _ P (mem_filter.1 hP).2

/-- **Edges of the graph of a uniform pairing**: if every vertex carries at most `d` half-edges,
then a set `E` of pairs of vertices is contained in the edge set for at most a proportion
`d ^ (2 |E|) / ∏_{j < |E|} (|H| - 2j - 1)` of the pairings.

Informal proof: if all of `E` consists of edges, choose for each `e = uv ∈ E` half-edges `x_e` at
`u` and `y_e` at `v` forming a block: at most `d ^ (2 |E|)` choices.  Blocks chosen for distinct
`e` are distinct, hence disjoint, and a given family of `|E|` disjoint pairs lies in the fraction
`1 / ∏_{j < |E|} (|H| - 2j - 1)` of the pairings. -/
theorem ncard_subset_edgeSet_graph_mul_le (vert : H → V) {d : ℕ}
    (hd : ∀ v, #{h | vert h = v} ≤ d) (E : Finset (Sym2 V)) :
    {P : Pairing (univ : Finset H) | ↑E ⊆ (graph vert P).edgeSet}.ncard *
        ∏ j ∈ range #E, (Fintype.card H - 2 * j - 1) ≤
      d ^ (2 * #E) * Fintype.card (Pairing (univ : Finset H)) := by
  classical
  -- the choices of one half-edge at each end of each `e ∈ E`, and the blocks they form
  set C : Finset (E → H × H) := Fintype.piFinset fun e =>
    univ.filter (fun h => vert h = e.val.out.1) ×ˢ
      univ.filter (fun h => vert h = e.val.out.2) with hC
  set blocks : (E → H × H) → Finset (Finset H) := fun f =>
    univ.image fun e => {(f e).1, (f e).2} with hblocks
  have hcard : #C ≤ d ^ (2 * #E) := by
    rw [hC, Fintype.card_piFinset]
    refine (prod_le_pow_card _ _ (d ^ 2) fun e _ => ?_).trans_eq
      (by rw [card_univ, Fintype.card_coe, pow_mul])
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (hd _) (hd _)
  have hout (e : Sym2 V) : s(e.out.1, e.out.2) = e := Quot.out_eq e
  have hsub : {P : Pairing (univ : Finset H) | ↑E ⊆ (graph vert P).edgeSet}.ncard ≤
      #(C.biUnion fun f => {P : Pairing (univ : Finset H) | blocks f ⊆ P.val.parts}) := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun P hP => ?_) (Finset.finite_toSet _)
    have h : ∀ e : E, ∃ xy : H × H, vert xy.1 = e.val.out.1 ∧ vert xy.2 = e.val.out.2 ∧
        {xy.1, xy.2} ∈ P.val.parts := fun e => exists_pair_mem_parts_of_adj (by
      rw [← SimpleGraph.mem_edgeSet, hout]
      exact hP e.property)
    choose f hf1 hf2 hfP using h
    refine mem_coe.2 (mem_biUnion.2 ⟨f, ?_, mem_filter.2 ⟨mem_univ _, fun B hB => ?_⟩⟩)
    · exact Fintype.mem_piFinset.2 fun e => mem_product.2
        ⟨mem_filter.2 ⟨mem_univ _, hf1 e⟩, mem_filter.2 ⟨mem_univ _, hf2 e⟩⟩
    · obtain ⟨e, -, rfl⟩ := mem_image.1 hB
      exact hfP e
  have hterm : ∀ f ∈ C, #{P : Pairing (univ : Finset H) | blocks f ⊆ P.val.parts} *
      ∏ j ∈ range #E, (Fintype.card H - 2 * j - 1) ≤
        Fintype.card (Pairing (univ : Finset H)) := fun f hf =>
    card_filter_image_pair_subset_parts_mul_le (vert := vert) (f := f) fun e => by
      have := Fintype.mem_piFinset.1 hf e
      rw [mem_product, mem_filter, mem_filter] at this
      rw [this.1.2, this.2.2, hout]
  calc {P : Pairing (univ : Finset H) | ↑E ⊆ (graph vert P).edgeSet}.ncard *
          ∏ j ∈ range #E, (Fintype.card H - 2 * j - 1)
      ≤ (∑ f ∈ C, #{P : Pairing (univ : Finset H) | blocks f ⊆ P.val.parts}) *
          ∏ j ∈ range #E, (Fintype.card H - 2 * j - 1) :=
        Nat.mul_le_mul_right _ (hsub.trans card_biUnion_le)
    _ ≤ #C * Fintype.card (Pairing (univ : Finset H)) := by
        rw [sum_mul]
        exact (sum_le_card_nsmul _ _ _ hterm).trans_eq (smul_eq_mul _ _)
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- **The configuration model is locally tree-like**: take models in which every vertex carries at
most `d` half-edges, with `|H i| → ∞` half-edges and `|V i| ≤ C |H i|` vertices (for `d`-regular
models `|H i| = d |V i|`).  Then the balls of radius `ℓ` in the graph of a uniform pairing are trees
with probability tending to `1`, uniformly in the centre.

Informal proof: by `ncard_subset_edgeSet_graph_mul_le`, `k ≤ 2 ℓ + 1` given edges are present with
probability at most `q ^ k`, `q = d² / (|H| - 4 ℓ - 1)`; apply
`SimpleGraph.eventually_forall_measureReal_not_isTree_ball_lt`. -/
theorem eventually_forall_ncard_not_isTree_ball_div_card_lt {I : Type*} {l : Filter I}
    {V H : I → Type*}
    [∀ i, Finite (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (vert : ∀ i, H i → V i) {d : ℕ} (hd : ∀ i v, #{h | vert i h = v} ≤ d) (ℓ : ℕ)
    {C : ℝ} (hC : ∀ᶠ i in l, (Nat.card (V i) : ℝ) ≤ C * Fintype.card (H i))
    (hH : Tendsto (fun i => Fintype.card (H i)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ v : V i, ({P : Pairing (univ : Finset (H i)) | ¬((graph (vert i) P).induce
          {w | (graph (vert i) P).edist v w ≤ ℓ}).IsTree}.ncard : ℝ) /
        Fintype.card (Pairing (univ : Finset (H i))) < ε := by
  let (i : I) : MeasurableSpace (Pairing (univ : Finset (H i))) := ⊤
  have (i : I) : MeasurableSingletonClass (Pairing (univ : Finset (H i))) := ⟨fun _ => trivial⟩
  have hreal (i : I) (s : Set (Pairing (univ : Finset (H i)))) :
      (uniformOn Set.univ).real s =
        (s.ncard : ℝ) / Fintype.card (Pairing (univ : Finset (H i))) := by
    rw [← s.toFinite.coe_toFinset, Finset.uniformOn_univ_real_finset, Set.ncard_coe_finset]
  have hlarge : ∀ᶠ i in l, 8 * ℓ + 2 ≤ Fintype.card (H i) := hH.eventually_ge_atTop _
  -- the edge probability of the comparison
  set q : I → ℝ := fun i => (d : ℝ) ^ 2 / ((Fintype.card (H i) : ℝ) - (4 * ℓ + 1)) with hq
  have hden : ∀ᶠ i in l, (0 : ℝ) < (Fintype.card (H i) : ℝ) - (4 * ℓ + 1) := by
    filter_upwards [hlarge] with i hi
    have : (4 * ℓ + 1 : ℝ) < Fintype.card (H i) := by exact_mod_cast (by omega)
    linarith
  have hq0 : Tendsto q l (𝓝 0) := Tendsto.const_div_atTop
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hH)) _
  simp only [← hreal]
  refine SimpleGraph.eventually_forall_measureReal_not_isTree_ball_lt (fun i => uniformOn Set.univ)
    (fun i => graph (vert i)) ℓ (c := 2 * C * (d : ℝ) ^ 2)
    (hden.mono fun i hi => div_nonneg (sq_nonneg _) hi.le) hq0 ?_ ?_ hε
  · filter_upwards [hC, hlarge, hden] with i hCi hi hdi
    have h2 : (Fintype.card (H i) : ℝ) ≤ 2 * ((Fintype.card (H i) : ℝ) - (4 * ℓ + 1)) := by
      have : (8 * ℓ + 2 : ℝ) ≤ Fintype.card (H i) := by exact_mod_cast hi
      linarith
    have hC0 : 0 ≤ C := by
      have hpos : (0 : ℝ) < Fintype.card (H i) := by exact_mod_cast (by omega)
      exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hCi) hpos
    rw [← mul_div_assoc, div_le_iff₀ hdi]
    calc (Nat.card (V i) : ℝ) * (d : ℝ) ^ 2
        ≤ C * (2 * ((Fintype.card (H i) : ℝ) - (4 * ℓ + 1))) * (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (hCi.trans (mul_le_mul_of_nonneg_left h2 hC0))
            (sq_nonneg _)
      _ = _ := by ring
  · filter_upwards [hlarge, hden] with i hi hdi E _ hE
    have hprod : (Fintype.card (H i) - (4 * ℓ + 1)) ^ #E ≤
        ∏ j ∈ range #E, (Fintype.card (H i) - 2 * j - 1) := by
      refine le_trans (by rw [card_range]) (pow_card_le_prod _ _ _ fun j hj => ?_)
      have := mem_range.1 hj
      omega
    have hnat := (Nat.mul_le_mul_left _ hprod).trans
      (ncard_subset_edgeSet_graph_mul_le (vert i) (hd i) E)
    have hcast : ((Fintype.card (H i) - (4 * ℓ + 1) : ℕ) : ℝ) =
        (Fintype.card (H i) : ℝ) - (4 * ℓ + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hreal, div_pow, ← pow_mul]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← hcast]
    exact_mod_cast hnat

end LocallyTreeLike

end Finpartition.Pairing
