/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelGraph
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelLimit
public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# The configuration model is regular with positive probability

The graph of a uniform pairing of a `d`-regular configuration model is `d`-regular, that is the
pairing has no loop and no double edge, with probability bounded below as the number of vertices
grows. The proof is by switching: exchanging partners between a loop or double edge and a far
away block strictly reduces the number of such blocks, so that the pairings with `k` of them are at
most `d (d + 1)` times as many as those with fewer.

## Main results

* `Finpartition.Pairing.exists_mul_card_le_card_filter_isRegularOfDegree`: the probability that
  the graph of the pairing is `d`-regular is bounded below;
* `Finpartition.Pairing.card_filter_graph_eq`: each `d`-regular graph is the graph of exactly
  `(d!) ^ |V|` pairings, so the graph of a pairing conditioned to be `d`-regular is a uniform
  `d`-regular graph;
* `Finpartition.Pairing.tendsto_sum_isRegularOfDegree_div`: a limit which holds over every dense
  family of pairings holds for uniform `d`-regular graphs.
-/

@[expose] public section

open Finset Filter
open scoped Topology

/-- The fibre of the first projection over a point has as many elements as the second factor. -/
theorem Finset.card_filter_univ_fst_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) : #{x : α × β | x.1 = a} = Fintype.card β := by
  rw [← univ_product_univ, filter_product_left fun x => x = a, card_product]
  simp [filter_eq']

namespace Finpartition.Pairing

variable {H V : Type*} [Fintype H] [DecidableEq H] [DecidableEq V] {vert : H → V}

/-- The other half-edge of the block of a half-edge. -/
local notation "mate " P:max h:max => (Subtype.val (Pairing.partner P (Finset.mem_univ h)))

/-- The loops and the parallel blocks of a pairing. -/
private def badParts (vert : H → V) (P : Pairing (univ : Finset H)) : Finset (Finset H) :=
  {B ∈ P.val.parts | #(B.image vert) = 1 ∨ ∃ C ∈ P.val.parts, C ≠ B ∧ C.image vert = B.image vert}

/-- The pairing obtained by renaming the half-edges. -/
private noncomputable def relabel (σ : H ≃ H) (P : Pairing (univ : Finset H)) :
    Pairing (univ : Finset H) :=
  ⟨(P.val.mapEquiv σ).copy (map_univ_equiv σ), fun B hB => by
    rw [copy_parts, parts_mapEquiv, Finset.mem_map] at hB
    obtain ⟨C, hC, rfl⟩ := hB
    exact (card_map _).trans (P.property C hC)⟩

private theorem mem_parts_relabel {σ : H ≃ H} {P : Pairing (univ : Finset H)} {B : Finset H} :
    B ∈ (relabel σ P).val.parts ↔ ∃ C ∈ P.val.parts, C.image σ = B := by
  rw [relabel, copy_parts, parts_mapEquiv, Finset.mem_map]
  refine exists_congr fun C => and_congr_right fun _ => ?_
  change C.map σ.toEmbedding = B ↔ _
  rw [map_eq_image]
  rfl

private theorem relabel_swap_relabel_swap (b c : H) (P : Pairing (univ : Finset H)) :
    relabel (Equiv.swap b c) (relabel (Equiv.swap b c) P) = P := by
  refine Subtype.ext (Finpartition.ext ?_)
  have h (C : Finset H) : (C.image (Equiv.swap b c)).image (Equiv.swap b c) = C := by
    rw [image_image]
    convert image_id (s := C)
    funext x
    simp
  ext B
  simp only [mem_parts_relabel]
  constructor
  · rintro ⟨C, ⟨D, hD, rfl⟩, rfl⟩
    rwa [h]
  · exact fun hB => ⟨_, ⟨B, hB, rfl⟩, h B⟩

omit [Fintype H] in
/-- Exchanging two elements outside a set does not change the set. -/
private theorem image_swap_eq_self {b c : H} {C : Finset H} (hb : b ∉ C) (hc : c ∉ C) :
    C.image (Equiv.swap b c) = C := by
  conv_rhs => rw [← image_id (s := C)]
  exact image_congr fun x hx => Equiv.swap_apply_of_ne_of_ne
    (fun h => hb (h ▸ hx)) fun h => hc (h ▸ hx)

/-- The blocks after exchanging the half-edges `b` and `c`, for blocks `{a, b}` and `{c, d}`. -/
private theorem mem_parts_relabel_swap {P : Pairing (univ : Finset H)} {a b c d : H}
    (hab : {a, b} ∈ P.val.parts) (hcd : {c, d} ∈ P.val.parts) (hne : a ≠ b) (hne' : c ≠ d)
    (hca : c ≠ a) (hdb : d ≠ b) :
    {a, c} ∈ (relabel (Equiv.swap b c) P).val.parts ∧
      {b, d} ∈ (relabel (Equiv.swap b c) P).val.parts ∧
      ∀ B, B ∈ (relabel (Equiv.swap b c) P).val.parts → B = {a, c} ∨ B = {b, d} ∨
        B ∈ P.val.parts ∧ B ≠ {a, b} ∧ B ≠ {c, d} := by
  have h1 : ({a, b} : Finset H).image (Equiv.swap b c) = {a, c} := by
    rw [image_insert, image_singleton, Equiv.swap_apply_of_ne_of_ne hne hca.symm,
      Equiv.swap_apply_left]
  have h2 : ({c, d} : Finset H).image (Equiv.swap b c) = {b, d} := by
    rw [image_insert, image_singleton, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hdb hne'.symm]
  refine ⟨mem_parts_relabel.2 ⟨_, hab, h1⟩, mem_parts_relabel.2 ⟨_, hcd, h2⟩, fun B hB => ?_⟩
  obtain ⟨C, hC, rfl⟩ := mem_parts_relabel.1 hB
  by_cases hC1 : C = {a, b}
  · exact .inl (hC1 ▸ h1)
  by_cases hC2 : C = {c, d}
  · exact .inr (.inl (hC2 ▸ h2))
  -- the other blocks contain neither `b` nor `c`
  have hbC : b ∉ C := fun h => hC1 (P.val.eq_of_mem_parts hC hab h (by simp))
  have hcC : c ∉ C := fun h => hC2 (P.val.eq_of_mem_parts hC hcd h (by simp))
  rw [image_swap_eq_self hbC hcC]
  exact .inr (.inr ⟨hC, hC1, hC2⟩)

variable [Fintype V]

omit [Fintype H] [Fintype V] in
private theorem image_pair (a b : H) : ({a, b} : Finset H).image vert = {vert a, vert b} := by
  rw [image_insert, image_singleton]

omit [Fintype V] in
private theorem adj_of_mem_parts {P : Pairing (univ : Finset H)} {B : Finset H}
    (hB : B ∈ P.val.parts) {u v : V} (huv : u ≠ v) (himg : B.image vert = {u, v}) :
    (graph vert P).Adj u v := by
  have h (w : V) (hw : w ∈ ({u, v} : Finset V)) : ∃ x ∈ B, vert x = w :=
    mem_image.1 (himg ▸ hw)
  exact ⟨huv, B, hB, h u (mem_insert_self _ _), h v (mem_insert_of_mem (mem_singleton_self v))⟩

omit [Fintype V] in
/-- A block which is not a loop and has no parallel block is not bad. -/
private theorem notMem_badParts_pair {P : Pairing (univ : Finset H)} {a b : H}
    (hne : vert a ≠ vert b)
    (h : ∀ C ∈ P.val.parts, C ≠ {a, b} → C.image vert ≠ {vert a, vert b}) :
    {a, b} ∉ badParts vert P := fun hB => by
  rcases (mem_filter.1 hB).2 with h1 | ⟨C, hC, hCne, hCi⟩
  · rw [image_pair, card_pair hne] at h1
    omega
  · exact h C hC hCne (hCi.trans (image_pair a b))

omit [Fintype V] in
/-- After exchanging `b` and `c`, the vertices of a bad block `{a, b}` which is not a loop are still
adjacent if `c` is not at one of them: the block has a parallel block, which is kept. -/
private theorem adj_relabel_swap {P : Pairing (univ : Finset H)} {a b c : H}
    (hab : {a, b} ∈ P.val.parts) (hbad : {a, b} ∈ badParts vert P)
    (hc : vert c ∉ ({vert a, vert b} : Finset V)) (hxy : vert a ≠ vert b) :
    (graph vert (relabel (Equiv.swap b c) P)).Adj (vert a) (vert b) := by
  obtain ⟨C, hC, hCne, hCi⟩ := (mem_filter.1 hbad).2.resolve_left (by
    rw [image_pair, card_pair hxy]
    omega)
  rw [image_pair] at hCi
  exact adj_of_mem_parts (B := C) (mem_parts_relabel.2 ⟨C, hC, image_swap_eq_self
    (fun h => hCne (P.val.eq_of_mem_parts hC hab h (by simp)))
    fun h => hc (hCi ▸ mem_image_of_mem vert h)⟩) hxy hCi

/-- **Switching reduces the number of bad blocks**: let `{a, b}` be a loop or parallel block and
`{c, d}` a block, not a loop, whose two vertices are neither vertices of `a`, `b` nor neighbours of
them.  Then exchanging `b` and `c` gives a pairing with fewer bad blocks, in which the vertex of
`b` is still the vertex of `a` or one of its neighbours. -/
private theorem card_badParts_relabel_swap_lt {P : Pairing (univ : Finset H)} {a b c d : H}
    (hab : {a, b} ∈ P.val.parts) (hcd : {c, d} ∈ P.val.parts) (hne : a ≠ b) (hne' : c ≠ d)
    (hbad : {a, b} ∈ badParts vert P) (hcd' : vert c ≠ vert d)
    (hfar : ∀ w ∈ ({vert c, vert d} : Finset V), ∀ u ∈ ({vert a, vert b} : Finset V),
      w ≠ u ∧ ¬(graph vert P).Adj u w) :
    #(badParts vert (relabel (Equiv.swap b c) P)) < #(badParts vert P) ∧
      vert b ∈ insert (vert a)
        ((graph vert (relabel (Equiv.swap b c) P)).neighborFinset (vert a)) := by
  have hc := hfar (vert c) (mem_insert_self _ _)
  have hd := hfar (vert d) (mem_insert_of_mem (mem_singleton_self _))
  have hax : vert a ∈ ({vert a, vert b} : Finset V) := mem_insert_self _ _
  have hby : vert b ∈ ({vert a, vert b} : Finset V) := mem_insert_of_mem (mem_singleton_self _)
  have hca : c ≠ a := fun h => (hc _ hax).1 (congrArg vert h)
  have hcb : c ≠ b := fun h => (hc _ hby).1 (congrArg vert h)
  have hdb : d ≠ b := fun h => (hd _ hby).1 (congrArg vert h)
  obtain ⟨hac, hbd, hcases⟩ := mem_parts_relabel_swap hab hcd hne hne' hca hdb
  -- no old block joins the vertices of a new one, and the two new ones join different vertices
  have hold {u w : V} (hu : u ∈ ({vert a, vert b} : Finset V))
      (hw : w ∈ ({vert c, vert d} : Finset V)) (B : Finset H) (hB : B ∈ P.val.parts) :
      B.image vert ≠ {u, w} := fun h =>
    (hfar w hw u hu).2 (adj_of_mem_parts hB (hfar w hw u hu).1.symm h)
  have hnew : ({vert a, vert c} : Finset V) ≠ {vert b, vert d} := fun h => by
    have h1 : vert c ∈ ({vert b, vert d} : Finset V) := h ▸ by simp
    rcases mem_insert.1 h1 with h1 | h1
    exacts [(hc _ hby).1 h1, hcd' (mem_singleton.1 h1)]
  refine ⟨card_lt_card ((ssubset_iff_of_subset fun B hB => ?_).2 ⟨{a, b}, hbad, fun h => ?_⟩), ?_⟩
  · rcases hcases B (mem_filter.1 hB).1 with rfl | rfl | ⟨hBP, -, -⟩
    · refine absurd hB (notMem_badParts_pair (hc _ hax).1.symm fun C hC hCne hCi => ?_)
      rcases hcases C hC with rfl | rfl | ⟨hCP, -, -⟩
      · exact hCne rfl
      · exact hnew (hCi.symm.trans (image_pair _ _))
      · exact hold hax (mem_insert_self _ _) C hCP hCi
    · refine absurd hB (notMem_badParts_pair (hd _ hby).1.symm fun C hC hCne hCi => ?_)
      rcases hcases C hC with rfl | rfl | ⟨hCP, -, -⟩
      · exact hnew ((image_pair _ _).symm.trans hCi)
      · exact hCne rfl
      · exact hold hby (mem_insert_of_mem (mem_singleton_self _)) C hCP hCi
    · refine mem_filter.2 ⟨hBP, (mem_filter.1 hB).2.imp_right fun ⟨C, hC, hCne, hCi⟩ => ?_⟩
      rcases hcases C hC with rfl | rfl | ⟨hCP, -, -⟩
      · exact (hold hax (mem_insert_self _ _) B hBP (hCi.symm.trans (image_pair _ _))).elim
      · exact (hold hby (mem_insert_of_mem (mem_singleton_self _)) B hBP
          (hCi.symm.trans (image_pair _ _))).elim
      · exact ⟨C, hCP, hCne, hCi⟩
  · rcases hcases _ (mem_filter.1 h).1 with h1 | h1 | ⟨-, h1, -⟩
    · have : b ∈ ({a, c} : Finset H) := h1 ▸ by simp
      rcases mem_insert.1 this with h2 | h2
      exacts [hne h2.symm, hcb (mem_singleton.1 h2).symm]
    · have : a ∈ ({b, d} : Finset H) := h1 ▸ by simp
      rcases mem_insert.1 this with h2 | h2
      exacts [hne h2, (hd _ hax).1 (congrArg vert (mem_singleton.1 h2)).symm]
    · exact h1 rfl
  · rw [mem_insert, or_iff_not_imp_left, SimpleGraph.mem_neighborFinset]
    exact fun hxy => adj_relabel_swap hab hbad (fun h => (hc _ h).1 rfl) (Ne.symm hxy)

omit [DecidableEq H] [Fintype V] in
/-- The half-edges at the vertices of `W` number at most `d |W|`. -/
private theorem card_filter_vert_mem_le {d : ℕ} (hd : ∀ v, #{h | vert h = v} ≤ d)
    (W : Finset V) : #{h | vert h ∈ W} ≤ #W * d := by
  classical
  have h : ({h | vert h ∈ W} : Finset H) = W.biUnion fun v => {h | vert h = v} := by
    ext h
    simp
  exact h ▸ card_biUnion_le_card_mul _ _ _ fun v _ => hd v

omit [Fintype V] in
private theorem card_biUnion_badParts (vert : H → V) (P : Pairing (univ : Finset H)) :
    #((badParts vert P).biUnion id) = 2 * #(badParts vert P) := by
  have hsub : badParts vert P ⊆ P.val.parts := filter_subset _ _
  rw [card_biUnion fun B hB C hC h => P.val.disjoint (hsub hB) (hsub hC) h, mul_comm]
  exact sum_const_nat fun B hB => P.property B (hsub hB)

omit [Fintype V] in
/-- For a half-edge `a` there are few blocks `{c, d}` which cannot be switched with the block of
`a`: all other `c` have `d` and `c` at distinct vertices away from the block of `a`. -/
private theorem exists_forbidden [Finite V] {d : ℕ} (hd : ∀ v, #{h | vert h = v} ≤ d)
    (P : Pairing (univ : Finset H)) (a : H) :
    ∃ I : Finset H, #I ≤ 4 * d * (d + 1) + 2 * #(badParts vert P) ∧ ∀ c ∉ I,
      vert c ≠ vert (mate P c) ∧ ∀ w ∈ ({vert c, vert (mate P c)} : Finset V),
        ∀ u ∈ ({vert a, vert (mate P a)} : Finset V), w ≠ u ∧ ¬(graph vert P).Adj u w := by
  have := Fintype.ofFinite V
  set N : Finset V := insert (vert a) (insert (vert (mate P a))
    ((graph vert P).neighborFinset (vert a) ∪ (graph vert P).neighborFinset (vert (mate P a))))
    with hN
  have hdeg (v : V) : #((graph vert P).neighborFinset v) ≤ d :=
    ((graph vert P).card_neighborFinset_eq_degree v).trans_le
      ((degree_graph_le vert P v).trans (hd v))
  have hNcard : #N ≤ 2 * (d + 1) := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (add_le_add (hdeg _) (hdeg _))) 1)) 1)
      |>.trans_eq (by ring)
  have h1 : #{c | vert c ∈ N} ≤ 2 * (d + 1) * d :=
    (card_filter_vert_mem_le hd _).trans (Nat.mul_le_mul_right d hNcard)
  have h2 : #{c | vert (mate P c) ∈ N} ≤ 2 * (d + 1) * d := by
    have hinv : Function.Involutive fun c => mate P c := fun c =>
      P.partner_partner (mem_univ c) (mem_univ _)
    refine le_trans (card_le_card_of_injOn (fun c => mate P c) (fun c hc => ?_)
      hinv.injective.injOn) h1
    simpa using hc
  have h3 : #{c | vert c = vert (mate P c)} ≤ 2 * #(badParts vert P) := by
    rw [← card_biUnion_badParts vert P]
    refine card_le_card fun c hc => mem_biUnion.2 ⟨{c, mate P c},
      mem_filter.2 ⟨P.partner_mem_parts (mem_univ c), .inl ?_⟩, mem_insert_self _ _⟩
    rw [image_pair, ← (mem_filter.1 hc).2, pair_eq_singleton, card_singleton]
  refine ⟨(univ.filter (fun c => vert c ∈ N) ∪ univ.filter fun c => vert (mate P c) ∈ N) ∪
    univ.filter fun c => vert c = vert (mate P c), ?_, fun c hc => ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans
      ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)))
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  refine ⟨hc3, fun w hw u hu => ?_⟩
  have hwN : w ∉ N := by
    rcases mem_insert.1 hw with rfl | hw
    exacts [hc1, mem_singleton.1 hw ▸ hc2]
  simp only [hN, mem_insert, mem_union, SimpleGraph.mem_neighborFinset, not_or] at hwN
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨hwN.1, hwN.2.2.1⟩
  · rw [mem_singleton.1 hu]
    exact ⟨hwN.2.1, hwN.2.2.2⟩

/-- Switching a half-edge `a` of a bad block with an admissible `c` reduces the number of bad
blocks, keeps the vertex of the old partner of `a` near that of `a`, and pairs `a` with `c`. -/
private theorem switch_spec {P : Pairing (univ : Finset H)} {a c : H}
    (ha : a ∈ (badParts vert P).biUnion id) (hc : vert c ≠ vert (mate P c))
    (hfar : ∀ w ∈ ({vert c, vert (mate P c)} : Finset V),
      ∀ u ∈ ({vert a, vert (mate P a)} : Finset V), w ≠ u ∧ ¬(graph vert P).Adj u w) :
    #(badParts vert (relabel (Equiv.swap (mate P a) c) P)) < #(badParts vert P) ∧
      vert (mate P a) ∈ insert (vert a)
        ((graph vert (relabel (Equiv.swap (mate P a) c) P)).neighborFinset (vert a)) ∧
      {a, c} ∈ (relabel (Equiv.swap (mate P a) c) P).val.parts := by
  obtain ⟨B, hB, haB⟩ := mem_biUnion.1 ha
  have hBeq : B = {a, mate P a} := P.val.eq_of_mem_parts (mem_filter.1 hB).1
    (P.partner_mem_parts (mem_univ a)) haB (mem_insert_self _ _)
  have hca : c ≠ a := fun h => (hfar _ (mem_insert_self _ _) _ (mem_insert_self _ _)).1
    (congrArg vert h)
  have hdb : mate P c ≠ mate P a := fun h => (hfar _ (mem_insert_of_mem
    (mem_singleton_self _)) _ (mem_insert_of_mem (mem_singleton_self _))).1 (congrArg vert h)
  have hab := P.partner_mem_parts (mem_univ a)
  have hcd := P.partner_mem_parts (mem_univ c)
  have haN := (P.partner_ne (mem_univ a)).symm
  have hcN := (P.partner_ne (mem_univ c)).symm
  have h := card_badParts_relabel_swap_lt hab hcd haN hcN (hBeq ▸ hB) hc hfar
  exact ⟨h.1, h.2, (mem_parts_relabel_swap hab hcd haN hcN hca hdb).1⟩

omit [Fintype V] in
/-- **The switching inequality**: with degrees at most `d`, each pairing with `k` bad blocks has
`2 k (|H| - 4 d (d + 1) - 2 k)` switchings, and each pairing with fewer is reached at most
`|H| d (d + 1)` times. -/
private theorem card_filter_card_badParts_eq_mul_le [Finite V] {d : ℕ}
    (hd : ∀ v, #{h | vert h = v} ≤ d) (k : ℕ) :
    #{P : Pairing (univ : Finset H) | #(badParts vert P) = k} *
        (2 * k * (Fintype.card H - (4 * d * (d + 1) + 2 * k))) ≤
      #{P : Pairing (univ : Finset H) | #(badParts vert P) < k} *
        (Fintype.card H * ((d + 1) * d)) := by
  have := Fintype.ofFinite V
  choose I hIcard hI using fun (P : Pairing (univ : Finset H)) (a : H) =>
    exists_forbidden (vert := vert) hd P a
  set X := ({P | #(badParts vert P) = k} : Finset (Pairing (univ : Finset H))).sigma
    fun P => ((badParts vert P).biUnion id).sigma fun a => (I P a)ᶜ with hX
  set Y := ({P | #(badParts vert P) < k} : Finset (Pairing (univ : Finset H))).sigma
    fun P => (univ : Finset H).sigma fun a =>
      {b | vert b ∈ insert (vert a) ((graph vert P).neighborFinset (vert a))} with hY
  have hXcard : #{P : Pairing (univ : Finset H) | #(badParts vert P) = k} *
      (2 * k * (Fintype.card H - (4 * d * (d + 1) + 2 * k))) ≤ #X := by
    rw [hX, card_sigma, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    rw [card_sigma, ← (mem_filter.1 hP).2, ← card_biUnion_badParts vert P, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun a _ => ?_
    rw [card_compl, card_biUnion_badParts]
    exact Nat.sub_le_sub_left (hIcard P a) _
  have hYcard : #Y ≤ #{P : Pairing (univ : Finset H) | #(badParts vert P) < k} *
      (Fintype.card H * ((d + 1) * d)) := by
    rw [hY, card_sigma, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun P _ => ?_
    rw [card_sigma, ← card_univ, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a _ => (card_filter_vert_mem_le hd _).trans
      (Nat.mul_le_mul_right d ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)))
    exact ((graph vert P).card_neighborFinset_eq_degree _).trans_le
      ((degree_graph_le vert P _).trans (hd _))
  have hsw (P : Pairing (univ : Finset H)) (a c : H) (ha : a ∈ (badParts vert P).biUnion id)
      (hc : c ∈ (I P a)ᶜ) :=
    switch_spec ha (hI P a c (mem_compl.1 hc)).1 (hI P a c (mem_compl.1 hc)).2
  refine hXcard.trans (le_trans (card_le_card_of_injOn
    (fun q => ⟨relabel (Equiv.swap (mate q.1 q.2.1) q.2.2) q.1, q.2.1, mate q.1 q.2.1⟩)
    (fun q hq => ?_) fun q hq q' hq' heq => ?_) hYcard)
  · simp only [hX, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and] at hq
    simp only [hY, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and]
    have h := hsw q.1 q.2.1 q.2.2 hq.2.1 hq.2.2
    exact ⟨h.1.trans_eq hq.1, h.2.1⟩
  -- the switching can be undone: `c` is the partner of `a` afterwards
  · obtain ⟨P, a, c⟩ := q
    obtain ⟨P', a', c'⟩ := q'
    simp only [hX, coe_sigma, Set.mem_sigma_iff, mem_coe] at hq hq'
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨hP, rfl, hb⟩ := heq
    have h := (hsw P a c hq.2.1 hq.2.2).2.2
    have h' := (hsw P' a c' hq'.2.1 hq'.2.2).2.2
    obtain rfl : c = c' := by
      rcases Finset.pair_eq_pair_iff.1 ((relabel (Equiv.swap (mate P a) c) P).val.eq_of_mem_parts h
        (hP ▸ h') (mem_insert_self _ _) (mem_insert_self _ _)) with h | h
      exacts [h.2, h.2.trans h.1]
    obtain rfl : P = P' := by
      rw [← relabel_swap_relabel_swap (mate P a) c P, hP, ← hb, relabel_swap_relabel_swap]
    rfl

omit [Fintype V] in
/-- A bound on the number of pairings with at most `K` bad blocks by the number with none. -/
private theorem card_filter_card_badParts_le_le [Finite V] {d : ℕ} (hd : ∀ v, #{h | vert h = v} ≤ d)
    (K : ℕ) (hH : 2 * (4 * d * (d + 1) + 2 * K) ≤ Fintype.card H) :
    #{P : Pairing (univ : Finset H) | #(badParts vert P) ≤ K} ≤
      (1 + d * (d + 1)) ^ K * #{P : Pairing (univ : Finset H) | #(badParts vert P) = 0} := by
  classical
  induction K with
  | zero => simp only [nonpos_iff_eq_zero, pow_zero, one_mul, le_refl]
  | succ K ih =>
    set A := #{P : Pairing (univ : Finset H) | #(badParts vert P) ≤ K} with hA
    set B := #{P : Pairing (univ : Finset H) | #(badParts vert P) = K + 1} with hB
    have hsplit : #{P : Pairing (univ : Finset H) | #(badParts vert P) ≤ K + 1} = A + B := by
      rw [hA, hB, ← card_union_of_disjoint]
      · congr 1
        ext P
        simp only [mem_union, mem_filter, mem_univ, true_and]
        omega
      · exact disjoint_filter.2 fun P _ h => by omega
    have hsw : B * (2 * (K + 1) * (Fintype.card H - (4 * d * (d + 1) + 2 * (K + 1)))) ≤
        A * (Fintype.card H * ((d + 1) * d)) := by
      have h := card_filter_card_badParts_eq_mul_le (vert := vert) hd (K + 1)
      simpa only [Nat.lt_succ_iff] using h
    have hBA : B ≤ d * (d + 1) * A := by
      have hpos : 0 < Fintype.card H := by
        rcases Nat.eq_zero_or_pos (Fintype.card H) with h | h
        · omega
        · exact h
      have hhalf : Fintype.card H ≤
          2 * (Fintype.card H - (4 * d * (d + 1) + 2 * (K + 1))) := by omega
      have h : B * (K + 1) * Fintype.card H ≤ d * (d + 1) * A * Fintype.card H := by
        calc B * (K + 1) * Fintype.card H
            ≤ B * (K + 1) * (2 * (Fintype.card H - (4 * d * (d + 1) + 2 * (K + 1)))) :=
              Nat.mul_le_mul_left _ hhalf
          _ = B * (2 * (K + 1) * (Fintype.card H - (4 * d * (d + 1) + 2 * (K + 1)))) := by ring
          _ ≤ A * (Fintype.card H * ((d + 1) * d)) := hsw
          _ = d * (d + 1) * A * Fintype.card H := by ring
      exact (Nat.le_mul_of_pos_right _ K.succ_pos).trans (Nat.le_of_mul_le_mul_right h hpos)
    rw [hsplit, pow_succ', mul_assoc]
    refine (Nat.add_le_add_left hBA A).trans ?_
    rw [show A + d * (d + 1) * A = (1 + d * (d + 1)) * A by ring]
    exact Nat.mul_le_mul_left _ (ih (by omega))

/-- There are at most as many bad blocks as loops and ordered pairs of parallel blocks. -/
private theorem card_badParts_le (P : Pairing (univ : Finset H)) :
    #(badParts vert P) ≤ #{B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} +
      #{p ∈ P.val.parts.offDiag | #(p.1.image vert) = 2 ∧ p.1.image vert = p.2.image vert} := by
  set loops := {B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} with hloops
  set par := {p ∈ P.val.parts.offDiag | #(p.1.image vert) = 2 ∧
    p.1.image vert = p.2.image vert} with hpar
  have hsub : badParts vert P ⊆ loops ∪ par.image Prod.fst := fun B hB => by
    obtain ⟨hBP, hB⟩ := mem_filter.1 hB
    have hBne : B.Nonempty := card_pos.1 (by rw [P.property B hBP]; omega)
    have hle : #(B.image vert) ≤ 2 := card_image_le.trans (P.property B hBP).le
    have hpos : 0 < #(B.image vert) := card_pos.2 (hBne.image vert)
    by_cases h1 : #(B.image vert) = 1
    · obtain ⟨v, hv⟩ := card_eq_one.1 h1
      exact mem_union_left _ (mem_filter.2 ⟨hBP, v, fun h hh =>
        mem_singleton.1 (hv ▸ mem_image_of_mem vert hh)⟩)
    obtain ⟨C, hC, hCB, himg⟩ := hB.resolve_left h1
    refine mem_union_right _ (mem_image.2 ⟨(B, C), mem_filter.2
      ⟨mem_offDiag.2 ⟨hBP, hC, hCB.symm⟩, ?_, himg.symm⟩, rfl⟩)
    change #(B.image vert) = 2
    omega
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

/-- A pairing without bad blocks has a graph in which every degree is the number of half-edges. -/
private theorem degree_graph_of_card_badParts_eq_zero {P : Pairing (univ : Finset H)}
    (h : #(badParts vert P) = 0) (v : V) : (graph vert P).degree v = #{h | vert h = v} := by
  refine le_antisymm (degree_graph_le vert P v) (not_lt.1 fun hlt => ?_)
  rw [card_eq_zero, badParts, filter_eq_empty_iff] at h
  have h1 : #{B ∈ P.val.parts | ∃ v, ∀ h ∈ B, vert h = v} = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun B hB ⟨w, hw⟩ => h hB (.inl ?_))
    have hBne : B.Nonempty := card_pos.1 (by rw [P.property B hB]; omega)
    rw [(image_congr fun x hx => hw x hx : B.image vert = B.image fun _ => w),
      image_const hBne, card_singleton]
  have h2 : #{p ∈ P.val.parts.offDiag |
      #(p.1.image vert) = 2 ∧ p.1.image vert = p.2.image vert} = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq ⟨_, himg⟩ => ?_)
    rw [mem_offDiag] at hq
    exact h hq.1 (.inr ⟨q.2, hq.2.1, hq.2.2.symm, himg.symm⟩)
  have h3 := card_filter_degree_graph_lt_le vert P
  rw [h1, h2, mul_zero, add_zero, Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at h3
  exact h3 (mem_univ v) hlt

section Probability

variable {I : Type*} {l : Filter I} {V H : I → Type*} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

open Classical in
/-- **A uniform pairing has a `d`-regular graph with probability bounded below**: for `d`-regular
configuration models, `d ≥ 1`, with `n → ∞` vertices.

Informal proof: the mean number of loops and double edges is bounded, so half of the pairings have
at most `K` bad blocks, and by switching these are at most `(1 + d (d + 1)) ^ K` times as many as
those with none. -/
theorem exists_mul_card_le_card_filter_isRegularOfDegree (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤
      #{P : Pairing (univ : Finset (H i)) | (graph (vert i) P).IsRegularOfDegree d} := by
  set M : ℝ := ((d : ℝ) - 1) / 2 + ((d : ℝ) - 1) ^ 2 / 2 + 1 with hM
  set K : ℕ := ⌈2 * M⌉₊ with hK
  have hd1' : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd1)
  have hM0 : 0 < M := by positivity
  refine ⟨(2 * ((1 + d * (d + 1)) ^ K : ℕ))⁻¹, by positivity, ?_⟩
  have h1 := tendsto_sum_card_loops_div_card (vert := vert) (n := fun i => Fintype.card (V i)) hd
    (fun _ => rfl) hn hd1 hH
  have h2 := tendsto_sum_card_parallel_div_card (vert := vert) (n := fun i => Fintype.card (V i)) hd
    (fun _ => rfl) hn hd1 hH
  have hHn (i : I) : Fintype.card (V i) ≤ Fintype.card (H i) := by
    rw [card_eq_mul_of_regular (vert i) (hd i)]
    exact Nat.le_mul_of_pos_right _ hd1
  filter_upwards [(h1.add h2).eventually_lt_const (show _ < M by linarith),
    (tendsto_atTop_mono hHn hn).eventually_ge_atTop (2 * (4 * d * (d + 1) + 2 * K)), hH]
    with i hmean hlarge heven
  set N := Fintype.card (Pairing (univ : Finset (H i))) with hN
  have hNpos : (0 : ℝ) < N :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (card_ne_zero_of_even (by rwa [card_univ])))
  set X : Pairing (univ : Finset (H i)) → ℕ := fun P => #(badParts (vert i) P) with hX
  -- Markov: few pairings have more than `K` bad blocks
  have hsum : ∑ P, (X P : ℝ) ≤ M * N := by
    rw [← add_div, div_lt_iff₀ hNpos, ← sum_add_distrib] at hmean
    refine (sum_le_sum fun P _ => ?_).trans hmean.le
    exact_mod_cast card_badParts_le (vert := vert i) P
  have hmarkov : (#{P | K < X P} : ℝ) * (2 * M) ≤ M * N := by
    refine le_trans ?_ hsum
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun P hP => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (mem_filter.1 hP).2.le)
  have hhalf : (N : ℝ) ≤ 2 * #{P | X P ≤ K} := by
    have h := card_filter_add_card_filter_not (s := univ) fun P => X P ≤ K
    simp only [not_le, card_univ, ← hN] at h
    have h' : (#{P | X P ≤ K} : ℝ) + #{P | K < X P} = N := by exact_mod_cast h
    have h'' : (#{P | K < X P} : ℝ) * 2 ≤ N :=
      le_of_mul_le_mul_right (a := M)
        (show (#{P | K < X P} : ℝ) * 2 * M ≤ N * M by linarith) hM0
    linarith
  -- the pairings without bad blocks have a regular graph
  have hzero : #{P | X P = 0} ≤
      #{P : Pairing (univ : Finset (H i)) | (graph (vert i) P).IsRegularOfDegree d} :=
    card_le_card fun P hP => mem_filter.2 ⟨mem_univ _, fun v =>
      (degree_graph_of_card_badParts_eq_zero (mem_filter.1 hP).2 v).trans (hd i v)⟩
  have hle := (card_filter_card_badParts_le_le (vert := vert i) (fun v => (hd i v).le) K
    hlarge).trans (Nat.mul_le_mul_left _ hzero)
  rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
  exact hhalf.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) zero_le_two)

end Probability

section Fiber

variable {d : ℕ}

omit [DecidableEq H] in
private theorem card_fiber_vert_eq_card_fiber_dart (hd : ∀ v, #{h | vert h = v} = d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) (v : V) :
    Fintype.card {h // vert h = v} = Fintype.card {x : G.Dart // x.fst = v} := by
  rw [Fintype.card_subtype, Fintype.card_subtype, hd, G.dart_fst_fiber_card_eq_degree, hG v]

/-- There are `(d!) ^ |V|` bijections from the half-edges to the darts which respect the vertex. -/
private theorem card_filter_dartEquiv (hd : ∀ v, #{h | vert h = v} = d) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    #{E : H ≃ G.Dart | ∀ h, (E h).fst = vert h} = d.factorial ^ Fintype.card V := by
  set F : Finset (H ≃ G.Dart) := {E | ∀ h, (E h).fst = vert h} with hF
  set E₀ : H ≃ G.Dart := Equiv.ofFiberEquiv fun v =>
    Fintype.equivOfCardEq (card_fiber_vert_eq_card_fiber_dart hd hG v) with hE₀
  have hE₀v (h : H) : (E₀ h).fst = vert h :=
    Equiv.ofFiberEquiv_map (f := vert) (g := fun x : G.Dart => x.fst) _ h
  -- composing with `E₀` identifies them with the permutations of the fibres of `vert`
  have h : Fintype.card {g : Equiv.Perm H // vert ∘ g = vert} = #F := by
    rw [← Fintype.card_coe F]
    refine Fintype.card_congr ((Equiv.equivCongr (Equiv.refl H) E₀).subtypeEquiv fun g => ?_)
    simp only [hF, mem_filter, mem_univ, true_and, funext_iff, Function.comp_apply]
    exact forall_congr' fun h => by
      rw [show ((Equiv.refl H).equivCongr E₀ g) h = E₀ (g h) from rfl, hE₀v]
  rw [← h, DomMulAct.stabilizer_card, prod_congr rfl (g := fun _ => d.factorial) fun v _ => by
    rw [Fintype.card_subtype, hd], prod_const, card_univ]

omit [Fintype V] [DecidableEq V] in
/-- If the partners are given by the reversal of darts, the vertex of the mate is the other
end of the dart. -/
private theorem vert_partner_eq_snd {G : SimpleGraph V} {P : Pairing (univ : Finset H)}
    {E : H ≃ G.Dart} (hE : ∀ h, (E h).fst = vert h) (hP : ∀ h, mate P h = E.symm (E h).symm)
    (h : H) : vert (mate P h) = (E h).snd := by
  rw [← hE, hP, Equiv.apply_symm_apply]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The pairing which reverses the darts of `G` has graph `G`. -/
private theorem graph_eq_of_partner_eq {G : SimpleGraph V} {P : Pairing (univ : Finset H)}
    {E : H ≃ G.Dart} (hE : ∀ h, (E h).fst = vert h)
    (hP : ∀ h, mate P h = E.symm (E h).symm) : graph vert P = G := by
  have hadj (h : H) : G.Adj (vert h) (vert (mate P h)) := by
    rw [vert_partner_eq_snd hE hP, ← hE]
    exact (E h).adj
  ext u v
  constructor
  · rintro ⟨huv, B, hB, ⟨x, hx, hxu⟩, y, hy, hyv⟩
    rw [P.parts_eq_image_partner] at hB
    obtain ⟨⟨h, _⟩, -, rfl⟩ := mem_image.1 hB
    replace hx : x = h ∨ x = mate P h := by simpa using hx
    replace hy : y = h ∨ y = mate P h := by simpa using hy
    subst hxu hyv
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd rfl huv, hadj _, (hadj _).symm, absurd rfl huv]
  · intro huv
    set h := E.symm ⟨(u, v), huv⟩ with hh
    have hu : vert h = u := by rw [← hE, hh, Equiv.apply_symm_apply]
    have hv : vert (mate P h) = v := by
      rw [vert_partner_eq_snd hE hP, hh, Equiv.apply_symm_apply]
    exact ⟨huv.ne, {h, mate P h}, P.partner_mem_parts (mem_univ h), ⟨h, mem_insert_self _ _, hu⟩,
      mate P h, by simp, hv⟩

/-- A pairing whose graph is the `d`-regular graph `G` reverses the darts of `G`: the vertices of
the partners of the half-edges at `v` are the `d` neighbours of `v`. -/
private theorem exists_dartEquiv_of_graph_eq (hd : ∀ v, #{h | vert h = v} = d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d)
    {P : Pairing (univ : Finset H)} (hP : graph vert P = G) :
    ∃ E : H ≃ G.Dart, (∀ h, (E h).fst = vert h) ∧ ∀ h, mate P h = E.symm (E h).symm := by
  set S : V → Finset V := fun v =>
    ({h | vert h = v} : Finset H).image fun h => vert (mate P h) with hS
  have hnbr (v : V) : G.neighborFinset v ⊆ (S v).erase v := fun u hu => by
    rw [SimpleGraph.mem_neighborFinset] at hu
    refine mem_erase.2 ⟨hu.ne', ?_⟩
    rw [← hP] at hu
    obtain ⟨hne, B, hB, ⟨x, hx, hxv⟩, y, hy, hyu⟩ := hu
    have hxy : x ≠ y := fun h => hne (by rw [← hxv, ← hyu, h])
    have hBp : B = {x, mate P x} :=
      P.val.eq_of_mem_parts hB (P.partner_mem_parts (mem_univ x)) hx (mem_insert_self _ _)
    refine mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hxv⟩, ?_⟩
    rcases mem_insert.1 (hBp ▸ hy) with h | h
    exacts [absurd h.symm hxy, mem_singleton.1 h ▸ hyu]
  have hcard (v : V) : #(S v) = d ∧ v ∉ S v := by
    have h1 := card_le_card (hnbr v)
    rw [G.card_neighborFinset_eq_degree, hG v] at h1
    have h2 : #(S v) ≤ d := card_image_le.trans (hd v).le
    refine ⟨le_antisymm h2 (h1.trans (card_le_card (erase_subset _ _))), fun hv => ?_⟩
    rw [card_erase_of_mem hv] at h1
    have h3 := card_pos.2 ⟨v, hv⟩
    omega
  have hadj (h : H) : G.Adj (vert h) (vert (mate P h)) := by
    have hne : vert h ≠ vert (mate P h) := fun e => (hcard (vert h)).2
      (mem_image.2 ⟨h, mem_filter.2 ⟨mem_univ _, rfl⟩, e.symm⟩)
    rw [← hP]
    exact ⟨hne, {h, mate P h}, P.partner_mem_parts (mem_univ h), ⟨h, mem_insert_self _ _, rfl⟩,
      mate P h, by simp, rfl⟩
  set e : H → G.Dart := fun h => ⟨(vert h, vert (mate P h)), hadj h⟩ with he
  have hinj : Function.Injective e := fun h h' hh => by
    have h1 : vert h = vert h' := congrArg (fun x : G.Dart => x.fst) hh
    have h2 : vert (mate P h) = vert (mate P h') := congrArg (fun x : G.Dart => x.snd) hh
    refine card_image_iff.1 ((hcard (vert h)).1.trans (hd _).symm) ?_ ?_ h2
    · simp
    · simp [h1]
  have hbij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2
    ⟨hinj, Fintype.card_congr (Equiv.ofFiberEquiv fun v =>
      Fintype.equivOfCardEq (card_fiber_vert_eq_card_fiber_dart hd hG v))⟩
  refine ⟨Equiv.ofBijective e hbij, fun _ => rfl, fun h => ?_⟩
  rw [eq_comm, Equiv.symm_apply_eq]
  exact SimpleGraph.Dart.ext _ _
    (Prod.ext rfl (congrArg vert (P.partner_partner (mem_univ h) (mem_univ _))).symm)

/-- **Each regular graph comes from `(d!) ^ |V|` pairings**: in a `d`-regular configuration model,
the pairings with graph `G`, for `G` a `d`-regular graph, are the bijections from the half-edges to
the darts of `G` which respect the vertex, followed by the reversal of darts. -/
theorem card_filter_graph_eq (hd : ∀ v, #{h | vert h = v} = d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d)
    [DecidablePred fun P : Pairing (univ : Finset H) => graph vert P = G] :
    #{P : Pairing (univ : Finset H) | graph vert P = G} = d.factorial ^ Fintype.card V := by
  have hpair (E : H ≃ G.Dart) :
      ∃ P : Pairing (univ : Finset H), ∀ h, mate P h = E.symm (E h).symm := by
    obtain ⟨P, hP⟩ := Pairing.exists_partner_eq (s := univ) (f := fun h => E.symm (E h).symm)
      (fun _ _ => mem_univ _) (fun h _ => by simp) fun h _ h' => by
        have := congrArg E h'
        rw [Equiv.apply_symm_apply] at this
        exact (E h).symm_ne this
    exact ⟨P, fun h => hP h (mem_univ h)⟩
  choose Φ hΦ using hpair
  rw [← card_filter_dartEquiv hd hG]
  symm
  refine card_bij (fun E _ => Φ E) (fun E hE => ?_) (fun E hE E' hE' h => ?_) fun P hP => ?_
  · exact mem_filter.2 ⟨mem_univ _, graph_eq_of_partner_eq (mem_filter.1 hE).2 (hΦ E)⟩
  · have hE1 := (mem_filter.1 hE).2
    have hE2 := (mem_filter.1 hE').2
    refine Equiv.ext fun x => SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
    · exact (hE1 x).trans (hE2 x).symm
    · change (E x).snd = (E' x).snd
      rw [← vert_partner_eq_snd hE1 (hΦ E), ← vert_partner_eq_snd hE2 (hΦ E'), h]
  · obtain ⟨E, hE, h⟩ := exists_dartEquiv_of_graph_eq hd hG (mem_filter.1 hP).2
    refine ⟨E, mem_filter.2 ⟨mem_univ _, hE⟩, Subtype.ext (Finpartition.ext ?_)⟩
    rw [Pairing.parts_eq_image_partner, P.parts_eq_image_partner]
    exact image_congr fun x _ => by rw [hΦ, h]

open Classical in
/-- **A pairing conditioned to have a regular graph gives a uniform regular graph**: averages of a
graph quantity over the pairings with `d`-regular graph and over the `d`-regular graphs agree. -/
theorem sum_filter_isRegularOfDegree_graph_div (hd : ∀ v, #{h | vert h = v} = d)
    (g : SimpleGraph V → ℝ) (b : ℝ) :
    (∑ P ∈ {P : Pairing (univ : Finset H) | (graph vert P).IsRegularOfDegree d},
          g (graph vert P)) /
        (#{P : Pairing (univ : Finset H) | (graph vert P).IsRegularOfDegree d} * b) =
      (∑ G : SimpleGraph V with G.IsRegularOfDegree d, g G) /
        (#{G : SimpleGraph V | G.IsRegularOfDegree d} * b) := by
  have hreg (P : Pairing (univ : Finset H)) (G : SimpleGraph V) (hPG : graph vert P = G) :
      (graph vert P).IsRegularOfDegree d ↔ G.IsRegularOfDegree d := by
    subst hPG
    exact forall_congr' fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact iff_of_eq (congrArg (fun s : Finset V => #s = d) (by ext; simp))
  set S := ({P : Pairing (univ : Finset H) | (graph vert P).IsRegularOfDegree d} :
    Finset (Pairing (univ : Finset H))) with hS
  set R := ({G : SimpleGraph V | G.IsRegularOfDegree d} : Finset (SimpleGraph V)) with hR
  have hmaps : ∀ P ∈ S, graph vert P ∈ R := fun P hP =>
    mem_filter.2 ⟨mem_univ _, (hreg P _ rfl).1 (mem_filter.1 hP).2⟩
  have hfib (G : SimpleGraph V) (hG : G ∈ R) :
      #{P ∈ S | graph vert P = G} = d.factorial ^ Fintype.card V := by
    have hGr := (mem_filter.1 hG).2
    refine (congrArg card ?_).trans (card_filter_graph_eq hd G hGr)
    ext P
    simp only [hS, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => (hreg P G h).2 hGr
  have hsum (f : SimpleGraph V → ℝ) :
      ∑ P ∈ S, f (graph vert P) = (d.factorial ^ Fintype.card V : ℕ) * ∑ G ∈ R, f G := by
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun G hG => ?_
    rw [sum_congr rfl (g := fun _ => f G) fun P hP => by rw [(mem_filter.1 hP).2], sum_const,
      hfib G hG, nsmul_eq_mul]
  have hcard : (#S : ℝ) = (d.factorial ^ Fintype.card V : ℕ) * #R := by
    simpa using hsum fun _ => 1
  rw [hsum, hcard, mul_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2
    (pow_ne_zero _ d.factorial_ne_zero))]

end Fiber

section Transfer

variable {I : Type*} {l : Filter I} {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

open Classical in
/-- **From pairings to uniform regular graphs**: if the average of a graph quantity over every
family of pairings of density bounded below tends to `L`, in the `d`-regular configuration model
with half-edges `V i × Fin d`, then its average over the `d`-regular graphs on `V i` tends
to `L`. -/
theorem tendsto_sum_isRegularOfDegree_div {d : ℕ} (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) (g : ∀ i, SimpleGraph (V i) → ℝ)
    (b : I → ℝ) {L : ℝ}
    (h : ∀ S : ∀ i, Finset (Pairing (univ : Finset (V i × Fin d))), ∀ c : ℝ, 0 < c →
      (∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (V i × Fin d))) ≤ #(S i)) →
      Tendsto (fun i => (∑ P ∈ S i, g i (graph Prod.fst P)) / (#(S i) * b i)) l (𝓝 L)) :
    Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d, g i G) /
      (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * b i)) l (𝓝 L) := by
  have hd (i : I) (v : V i) : #{h : V i × Fin d | h.1 = v} = d := by
    rw [card_filter_univ_fst_eq, Fintype.card_fin]
  obtain ⟨c, hc, hS⟩ := exists_mul_card_le_card_filter_isRegularOfDegree (l := l)
    (fun i => (Prod.fst : V i × Fin d → V i)) hd hd1 hn (by simpa using hev)
  exact (h _ c hc hS).congr fun i => sum_filter_isRegularOfDegree_graph_div (hd i) (g i) (b i)

end Transfer

end Finpartition.Pairing
