/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.Equiv

/-!
# Partition sums and the cumulant transform

This file defines the combinatorial transforms used for moments, cumulants, and Wick expansions, and
proves Möbius inversion for them. It has no probability or measure-theory imports.

## Main definitions

* `Finpartition.blockProduct`: product of a block weight over the parts of a partition.
* `Finpartition.partitionTransform`: sum of block products over all partitions.
* `Finpartition.cumulantTransform`: the signed Möbius transform on set partitions.

Pairings are in `Order/Partition/Pairing.lean`, and the partitions of a disjoint union in
`Order/Partition/BlockMatching.lean`.

## Implementation notes

The lemmas on the partition into one part and the partition obtained by adding a block are those of
Tau Ceti and Mathlib. Equivalences of element types act on partitions
through `Finpartition.map`.

References:

* Mathlib's finite-partition implementation:
  `Mathlib.Order.Partition.Finpartition`
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*:
  <https://doi.org/10.1007/BF00531932>
-/

@[expose] public section

open scoped BigOperators

namespace Finpartition

variable {α β R : Type*} [DecidableEq α]

/-- Removing one of its parts `b` from a finite partition deletes exactly this part. -/
theorem parts_avoid_of_mem {γ : Type*} [GeneralizedBooleanAlgebra γ] [DecidableEq γ] {a b : γ}
    (P : Finpartition a) (hb : b ∈ P.parts) : (P.avoid b).parts = P.parts.erase b := by
  ext c
  rw [Finset.mem_erase, mem_avoid]
  constructor
  · rintro ⟨d, hd, hdb, rfl⟩
    have hne : d ≠ b := fun h => hdb h.le
    have hdisj : Disjoint d b := P.disjoint hd hb hne
    rw [hdisj.sdiff_eq_left]
    exact ⟨hne, hd⟩
  · rintro ⟨hne, hc⟩
    have hdisj : Disjoint c b := P.disjoint hc hb hne
    exact ⟨c, hc, fun h => P.ne_bot hc (hdisj.eq_bot_of_le h), hdisj.sdiff_eq_left⟩

/-- A nonzero element disjoint from `a` is not a part of a finite partition of `a`. -/
theorem notMem_parts_of_disjoint {γ : Type*} [Lattice γ] [OrderBot γ] {a b : γ}
    (P : Finpartition a) (hb : b ≠ ⊥) (hab : Disjoint a b) : b ∉ P.parts :=
  fun h => hb (hab.symm.eq_bot_of_le (P.le h))

/-- Finite partitions of equal elements with the same parts are heterogeneously equal. -/
theorem heq_of_parts_eq {γ : Type*} [Lattice γ] [OrderBot γ] {a b : γ} (h : a = b)
    {P : Finpartition a} {Q : Finpartition b} (hparts : P.parts = Q.parts) : P ≍ Q := by
  subst h
  exact heq_of_eq (Finpartition.ext hparts)

/-- The product of `f` over all blocks of a finite partition. -/
def blockProduct [CommMonoid R] {s : Finset α} (P : Finpartition s)
    (f : Finset α → R) : R :=
  ∏ B ∈ P.parts, f B

/-- The defining formula of `blockProduct`, for rewriting. -/
theorem blockProduct_def [CommMonoid R] {s : Finset α} (P : Finpartition s) (f : Finset α → R) :
    P.blockProduct f = ∏ B ∈ P.parts, f B := rfl

/-- Adding a new block multiplies the block product by the value of the block. -/
theorem blockProduct_extend [CommMonoid R] {s t B : Finset α} (P : Finpartition s) (hB : B ≠ ∅)
    (hdisj : Disjoint s B) (hsup : s ∪ B = t) (f : Finset α → R) :
    (P.extend hB hdisj hsup).blockProduct f = f B * P.blockProduct f := by
  rw [blockProduct, blockProduct, extend_parts,
    Finset.prod_insert (P.notMem_parts_of_disjoint hB hdisj)]

/-- The block product is the value of one block times the block product of the others. -/
theorem blockProduct_eq_mul_blockProduct_avoid [CommMonoid R] {s B : Finset α}
    (P : Finpartition s) (hB : B ∈ P.parts) (f : Finset α → R) :
    P.blockProduct f = f B * (P.avoid B).blockProduct f := by
  rw [blockProduct, blockProduct, P.parts_avoid_of_mem hB, Finset.mul_prod_erase _ _ hB]

/-- The partition transform: sum over partitions of the product of their block weights. -/
def partitionTransform [CommSemiring R] (f : Finset α → R) (s : Finset α) : R :=
  ∑ P : Finpartition s, P.blockProduct f

/-- The Möbius coefficient of a partition in the interval ending at the indiscrete partition. -/
def cumulantCoefficient [CommRing R] {s : Finset α} (P : Finpartition s) : R :=
  (-1 : R) ^ (P.parts.card - 1) * (P.parts.card - 1).factorial

/-- The defining formula of `cumulantCoefficient`, for rewriting. -/
theorem cumulantCoefficient_def [CommRing R] {s : Finset α} (P : Finpartition s) :
    cumulantCoefficient P =
      (-1 : R) ^ (P.parts.card - 1) * (P.parts.card - 1).factorial := rfl

/-- The cumulant transform, with conventional value zero on the empty set. -/
def cumulantTransform [CommRing R] (f : Finset α → R) (s : Finset α) : R :=
  if s = ∅ then 0 else
    ∑ P : Finpartition s, cumulantCoefficient P * P.blockProduct f

/-- Reindex a finite partition along an equivalence of the element types. This is
`Finpartition.map` for the action of the equivalence on finite sets, with carrier `s.map e`. -/
def mapEquiv [DecidableEq β] (e : α ≃ β) {s : Finset α} (P : Finpartition s) :
    Finpartition (s.map e.toEmbedding) :=
  P.map (e := { toEquiv := e.finsetCongr, map_rel_iff' := by simp })

/-- Reindexing maps every block along the same equivalence. -/
theorem parts_mapEquiv [DecidableEq β] (e : α ≃ β) {s : Finset α}
    (P : Finpartition s) :
    (P.mapEquiv e).parts = P.parts.map e.finsetCongr.toEmbedding := rfl

omit [DecidableEq α] in
/-- Reindexing a family of finite sets along `e` and then along `e.symm` recovers the family. -/
lemma map_finsetCongr_symm (e : α ≃ β) (S : Finset (Finset α)) :
    (S.map e.finsetCongr.toEmbedding).map e.symm.finsetCongr.toEmbedding = S := by
  rw [Finset.map_map]
  convert Finset.map_refl
  ext B : 1
  simp [Finset.map_map]

/-- Reindexing a finite partition along `e` as an equivalence of partition types. -/
def mapEquivEquiv [DecidableEq β] (e : α ≃ β) (s : Finset α) :
    Finpartition s ≃ Finpartition (s.map e.toEmbedding) where
  toFun P := mapEquiv e P
  invFun Q := (mapEquiv e.symm Q).copy (by simp [Finset.map_map])
  left_inv P := Finpartition.ext (map_finsetCongr_symm e P.parts)
  right_inv Q := Finpartition.ext (map_finsetCongr_symm e.symm Q.parts)

/-- Block products are natural under reindexing.

Informal proof: rewrite the parts with `parts_mapEquiv` and apply `Finset.prod_map`. -/
theorem blockProduct_mapEquiv [DecidableEq β] [CommMonoid R] (e : α ≃ β)
    {s : Finset α} (P : Finpartition s) (f : Finset β → R) :
    (P.mapEquiv e).blockProduct f = P.blockProduct (fun B ↦ f (B.map e.toEmbedding)) := by
  simp_rw [blockProduct, parts_mapEquiv]
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro B _
  rfl

/-- A block product over a partition `Q` of `s.map e` is the block product of the pulled-back weight
over the pullback `Q.comap e`. -/
theorem blockProduct_comap [DecidableEq β] [CommMonoid R] (e : α ↪ β) {s : Finset α}
    (Q : Finpartition (s.image e)) (f : Finset β → R) :
    (Q.comap e).blockProduct (fun B ↦ f (B.map e)) = Q.blockProduct f := by
  rw [blockProduct, blockProduct, prod_parts_comap]
  exact Finset.prod_congr rfl fun C hC ↦ by
    rw [Finset.map_eq_image, image_filter_mem_of_mem_parts hC]

/-- The partition transform commutes with reindexing along an injective map.

Informal proof: pulling partitions back along `e` is a bijection from the partitions of the image of
`s` onto those of `s`, and `blockProduct_comap` identifies corresponding summands. -/
theorem partitionTransform_map [DecidableEq β] [CommSemiring R] (e : α ↪ β)
    (f : Finset β → R) (s : Finset α) :
    partitionTransform f (s.map e) = partitionTransform (fun B ↦ f (B.map e)) s := by
  rw [Finset.map_eq_image]
  refine Fintype.sum_equiv (comapOrderIso e e.injective.injOn rfl).toEquiv _ _ fun Q ↦ ?_
  rw [OrderIso.coe_toEquiv, comapOrderIso_apply, copy_rfl, blockProduct_comap]

/-- The cumulant transform commutes with reindexing along an injective map.

Informal proof: use the same bijection as for `partitionTransform_map`; it preserves the number of
blocks, hence also `cumulantCoefficient`. -/
theorem cumulantTransform_map [DecidableEq β] [CommRing R] (e : α ↪ β)
    (f : Finset β → R) (s : Finset α) :
    cumulantTransform f (s.map e) = cumulantTransform (fun B ↦ f (B.map e)) s := by
  rw [cumulantTransform, cumulantTransform, Finset.map_eq_image]
  simp only [Finset.image_eq_empty]
  split_ifs
  · rfl
  · refine Fintype.sum_equiv (comapOrderIso e e.injective.injOn rfl).toEquiv _ _ fun Q ↦ ?_
    rw [OrderIso.coe_toEquiv, comapOrderIso_apply, copy_rfl, blockProduct_comap,
      cumulantCoefficient_def, cumulantCoefficient_def, card_parts_comap]

/-- The block product of a bound partition factors over the outer partition.

Informal proof: expand `Finpartition.bind_parts` as a disjoint bi-union and use
`Finset.prod_biUnion`; disjointness is supplied by the outer partition.
(Source: Partition of a set, Wikipedia, https://en.wikipedia.org/wiki/Partition_of_a_set) -/
theorem blockProduct_bind [CommMonoid R] {s : Finset α} (P : Finpartition s)
    (Q : ∀ B ∈ P.parts, Finpartition B) (f : Finset α → R) :
    (P.bind Q).blockProduct f = ∏ B : P.parts, (Q B.val B.property).blockProduct f := by
  simp_rw [blockProduct]
  rw [bind_parts, Finset.prod_biUnion]
  · apply Finset.prod_congr rfl
    intro B hB
    rfl
  · intro B _ C _ hBC
    dsimp [Function.onFun]
    apply Finset.disjoint_left.mpr
    intro X hXB hXC
    have h1 : X ⊆ B.val := (Q B.val B.property).subset hXB
    have h2 : X ⊆ C.val := (Q C.val C.property).subset hXC
    have h3 : X ⊆ B.val ∩ C.val := Finset.subset_inter h1 h2
    have hBC_ne : B.val ≠ C.val := Subtype.coe_ne_coe.mpr hBC
    have h4 : Disjoint B.val C.val := P.disjoint B.property C.property hBC_ne
    have h5 : B.val ∩ C.val = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h4
    rw [h5] at h3
    have h6 : X = ∅ := Finset.subset_empty.mp h3
    subst h6
    have h7 : ∅ ∉ (Q B.val B.property).parts := (Q B.val B.property).bot_notMem
    exact h7 hXB

/-- Summing over refinements of every block factors as a product of partition transforms.

Informal proof: apply `blockProduct_bind`, then distribute the finite product over the independent
finite sums with `Fintype.prod_sum`.
(Source: Partition of a set, Wikipedia, https://en.wikipedia.org/wiki/Partition_of_a_set) -/
theorem partitionTransform_bind [CommSemiring R] {s : Finset α} (P : Finpartition s)
    (f : Finset α → R) :
    (∑ Q : ∀ B : P.parts, Finpartition B.val,
      (P.bind (fun B hB ↦ Q ⟨B, hB⟩)).blockProduct f) =
      ∏ B : P.parts, partitionTransform f B.val := by
  simp_rw [blockProduct_bind, partitionTransform]
  exact Fintype.prod_sum (fun (B : P.parts) (q : Finpartition B.val) ↦ q.blockProduct f) |>.symm

/-- The coefficient identity for the Möbius inversion on the partition lattice.

For a partition `T` of a nonempty set `s` and a distinguished element `a ∈ s`, the signed sum
`c T + Σ_{D ∈ T.parts, a ∉ D} c (T without D)` is `1` exactly when `T` is the one-block
partition `⊤`, and `0` otherwise.  For `k = |T.parts| ≥ 2` blocks the cancellation is the
identity `(-1)^(k-1)(k-1)! + (k-1)(-1)^(k-2)(k-2)! = 0`. -/
private lemma cumulantCoefficient_sum_coarser [CommRing R] (s : Finset α) (a : α) (ha : a ∈ s)
    (T : Finpartition s) :
    cumulantCoefficient T + ∑ D ∈ T.parts with a ∉ D, cumulantCoefficient (T.avoid D) =
      if T = ⊤ then (1 : R) else 0 := by
  have hs : s ≠ ⊥ := Finset.ne_empty_iff_nonempty.2 ⟨a, ha⟩
  by_cases hT : T = ⊤
  · -- the only block contains `a`, and the coefficient of one block is `1`
    subst hT
    simp [parts_top hs, Finset.filter_singleton, ha, cumulantCoefficient]
  -- otherwise there are `k + 2` blocks
  have hk : ∃ k, T.parts.card = k + 2 := by
    have h1 : T.parts.card ≠ 1 := fun h => hT ((card_parts_eq_one_iff hs).1 h)
    have h0 : 0 < T.parts.card := Finset.card_pos.2 (T.parts_nonempty hs)
    exact ⟨T.parts.card - 2, by omega⟩
  obtain ⟨k, hk⟩ := hk
  -- the blocks avoiding `a` are the blocks other than `T.part a`
  have hfilter : {D ∈ T.parts | a ∉ D} = T.parts.erase (T.part a) := by
    ext D
    rw [Finset.mem_filter, Finset.mem_erase, and_comm, and_congr_left_iff]
    exact fun hD => not_congr ⟨fun h => (T.part_eq_of_mem hD h).symm, fun h => h ▸ T.mem_part ha⟩
  have hsummand : ∀ D ∈ T.parts.filter (a ∉ ·),
      cumulantCoefficient (T.avoid D) = (-1 : R) ^ k * k.factorial := fun D hD => by
    have hD := (Finset.mem_filter.1 hD).1
    rw [cumulantCoefficient, T.parts_avoid_of_mem hD, Finset.card_erase_of_mem hD, hk]
    simp
  have hcard : (T.parts.erase (T.part a)).card = k + 1 := by
    rw [Finset.card_erase_of_mem (T.part_mem.2 ha), hk, Nat.add_succ_sub_one]
  have hsum : ∑ D ∈ T.parts with a ∉ D, cumulantCoefficient (T.avoid D) =
      (k + 1) • ((-1 : R) ^ k * k.factorial) := by
    rw [Finset.sum_congr rfl hsummand, Finset.sum_const, hfilter, hcard]
  rw [ite_eq_right hT, hsum, cumulantCoefficient, hk]
  simp only [Nat.add_succ_sub_one, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  rw [mul_neg_one, neg_mul, mul_left_comm, neg_add_cancel]

/-- Reindexing of a sum over the partitions of the proper subsets `B` of `s` which contain `a`:
adding the block `s \ B` gives the partitions of `s` with a distinguished block `D` which does not
contain `a`, and deleting `D` is the inverse. -/
private lemma sum_sigma_extend_sdiff [CommRing R] (f : Finset α → R) (s : Finset α) (a : α)
    (ha : a ∈ s) :
    ∑ x ∈ (s.powerset.filter fun B => a ∈ B ∧ B ≠ s).sigma
        fun B => (Finset.univ : Finset (Finpartition B)),
      cumulantCoefficient x.2 * x.2.blockProduct f * f (s \ x.1) =
    ∑ y ∈ (Finset.univ : Finset (Finpartition s)).sigma fun T => {D ∈ T.parts | a ∉ D},
      cumulantCoefficient (y.1.avoid y.2) * y.1.blockProduct f := by
  have hB {x : Σ B : Finset α, Finpartition B}
      (hx : x ∈ (s.powerset.filter fun B => a ∈ B ∧ B ≠ s).sigma
        fun B => (Finset.univ : Finset (Finpartition B))) :
      x.1 ⊆ s ∧ a ∈ x.1 ∧ s \ x.1 ≠ ∅ := by
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
    exact ⟨hx.1.1, hx.1.2.1, fun h =>
      hx.1.2.2 (hx.1.1.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h))⟩
  have hD {y : Σ _ : Finpartition s, Finset α}
      (hy : y ∈ (Finset.univ : Finset (Finpartition s)).sigma fun T => {D ∈ T.parts | a ∉ D}) :
      y.2 ∈ y.1.parts ∧ a ∉ y.2 := Finset.mem_filter.1 (Finset.mem_sigma.1 hy).2
  refine (Finset.sum_bij' (fun y _ => ⟨s \ y.2, y.1.avoid y.2⟩)
    (fun x hx => ⟨x.2.extend (hB hx).2.2 Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset (hB hx).1), s \ x.1⟩) ?_ ?_ ?_ ?_ ?_).symm
  · intro y hy
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset,
      Finset.mem_sdiff.2 ⟨ha, (hD hy).2⟩, fun h => y.1.ne_empty (hD hy).1 ?_⟩, Finset.mem_univ _⟩
    rw [← Finset.inter_eq_right.2 (y.1.subset (hD hy).1)]
    exact Finset.disjoint_iff_inter_eq_empty.1 (Finset.sdiff_eq_self_iff_disjoint.1 h)
  · intro x hx
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
      ⟨Finset.mem_insert_self _ _, fun h => (Finset.mem_sdiff.1 h).2 (hB hx).2.1⟩⟩
  · intro y hy
    have hsdiff : s \ (s \ y.2) = y.2 := Finset.sdiff_sdiff_eq_self (y.1.subset (hD hy).1)
    refine Sigma.ext (Finpartition.ext ?_) (heq_of_eq hsdiff)
    rw [extend_parts, y.1.parts_avoid_of_mem (hD hy).1, hsdiff, Finset.insert_erase (hD hy).1]
  · intro x hx
    refine Sigma.ext (Finset.sdiff_sdiff_eq_self (hB hx).1)
      (heq_of_parts_eq (Finset.sdiff_sdiff_eq_self (hB hx).1) ?_)
    rw [parts_avoid_of_mem _ (Finset.mem_insert_self _ _), extend_parts,
      Finset.erase_insert (x.2.notMem_parts_of_disjoint (hB hx).2.2 Finset.disjoint_sdiff)]
  · intro y hy
    have hsdiff : s \ (s \ y.2) = y.2 := Finset.sdiff_sdiff_eq_self (y.1.subset (hD hy).1)
    rw [hsdiff, y.1.blockProduct_eq_mul_blockProduct_avoid (hD hy).1, mul_assoc, mul_comm (f y.2)]

/-- Recursion for the cumulant transform: `K s = f s - ∑ K B * f (s \ B)`, the sum over the proper
subsets `B` of `s` which contain a fixed element `a` of `s`.  This is also the regrouping identity
behind the Möbius inversion.

Expanding every `cumulantTransform` in `K f s + Σ_{B ⊊ s, a ∈ B} K f B * f (s \ B)` and
reindexing the second double sum by the partition `T` of `s` obtained by adding the block `s \ B`
yields, for each partition `T` of `s`, the coefficient
`c T + Σ_{D ∈ T.parts, a ∉ D} c (T without D)`, which is `1` for `T = ⊤` and `0` otherwise
(`cumulantCoefficient_sum_coarser`).  Only the one-block partition survives. -/
theorem cumulantTransform_add_sum_powerset [CommRing R] (f : Finset α → R) (s : Finset α) (a : α)
    (ha : a ∈ s) :
    cumulantTransform f s +
      ∑ B ∈ s.powerset.filter (fun B => a ∈ B ∧ B ≠ s),
        cumulantTransform f B * f (s \ B) = f s := by
  have hK {u : Finset α} (hu : a ∈ u) :
      cumulantTransform f u = ∑ Q : Finpartition u, cumulantCoefficient Q * Q.blockProduct f := by
    simp [cumulantTransform, Finset.ne_empty_of_mem hu]
  have hexpand : ∑ B ∈ s.powerset.filter (fun B => a ∈ B ∧ B ≠ s),
        cumulantTransform f B * f (s \ B) =
      ∑ x ∈ (s.powerset.filter fun B => a ∈ B ∧ B ≠ s).sigma
          fun B => (Finset.univ : Finset (Finpartition B)),
        cumulantCoefficient x.2 * x.2.blockProduct f * f (s \ x.1) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun B hB => by
      rw [hK (Finset.mem_filter.1 hB).2.1, Finset.sum_mul]
  have hreindex := hexpand.trans (sum_sigma_extend_sdiff f s a ha)
  rw [Finset.sum_sigma] at hreindex
  rw [hK ha, hreindex, ← Finset.sum_add_distrib]
  -- the coefficient of `T.blockProduct f` is `1` for `T = ⊤` and `0` otherwise
  have hcoeff (T : Finpartition s) : cumulantCoefficient T * T.blockProduct f +
      ∑ D ∈ T.parts with a ∉ D, cumulantCoefficient (T.avoid D) * T.blockProduct f =
        if T = ⊤ then T.blockProduct f else 0 := by
    rw [← Finset.sum_mul, ← add_mul, cumulantCoefficient_sum_coarser s a ha T]
    split_ifs <;> simp
  simp only [hcoeff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [blockProduct, parts_top (Finset.ne_empty_of_mem ha), Finset.prod_singleton]

/-- The partition transform of the empty set is the empty product `1`. -/
private lemma partitionTransform_empty [CommSemiring R] (g : Finset α → R) :
    partitionTransform g ∅ = 1 := by
  have hbot : (∅ : Finset α) = ⊥ := rfl
  rw [hbot]
  have hparts : (default : Finpartition (⊥ : Finset α)).parts = ∅ := by simp
  simpa [partitionTransform, blockProduct, hparts] using
    (Fintype.sum_unique (fun P : Finpartition (⊥ : Finset α) ↦ P.blockProduct g))

/-- Deleting the block of `a` after adding a block `B` which contains `a` recovers the original
partition. The two carriers `s \ B` and `s \ (Q.extend ...).part a` are equal, but not by
definition. -/
private lemma heq_avoid_part_extend {s B : Finset α} {a : α} (hBne : B ≠ ∅) (hBsub : B ⊆ s)
    (Q : Finpartition (s \ B)) (haB : a ∈ B) :
    (Q.extend hBne disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hBsub)).avoid
      ((Q.extend hBne disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hBsub)).part a)
        ≍ Q := by
  have hpart := part_eq_of_mem
    (Q.extend hBne disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hBsub))
    (Finset.mem_insert_self B Q.parts) haB
  refine heq_of_parts_eq (congrArg (s \ ·) hpart) ?_
  rw [parts_avoid_of_mem _ (part_mem _ |>.2 (hBsub haB)), hpart, extend_parts,
    Finset.erase_insert (Q.notMem_parts_of_disjoint hBne disjoint_sdiff_self_left)]

/-- The partition transform decomposes by the block `B` containing a fixed element `a`: a partition
of `s` is determined by `B` and the induced partition of the complement `s \ B`. -/
theorem partitionTransform_eq_sum_powerset [CommSemiring R] (g : Finset α → R) {s : Finset α}
    {a : α} (ha : a ∈ s) :
    partitionTransform g s = ∑ B ∈ s.powerset with a ∈ B, g B * partitionTransform g (s \ B) := by
  have hB {x : Σ B : Finset α, Finpartition (s \ B)}
      (hx : x ∈ ({B ∈ s.powerset | a ∈ B}).sigma fun B => (Finset.univ : Finset _)) :
      x.1 ⊆ s ∧ a ∈ x.1 := by
    simpa using hx
  simp only [partitionTransform, Finset.mul_sum]
  rw [Finset.sum_sigma']
  -- reindex along the bijection `P ↦ (P.part a, P without this block)`
  refine Finset.sum_bij' (fun P _ => ⟨P.part a, P.avoid (P.part a)⟩)
    (fun x hx => x.2.extend (Finset.ne_empty_of_mem (hB hx).2) disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset (hB hx).1)) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · exact fun P _ => by simp [P.part_subset a, P.mem_part ha]
  · exact fun P _ => Finpartition.ext (by
      rw [extend_parts, P.parts_avoid_of_mem (P.part_mem.2 ha),
        Finset.insert_erase (P.part_mem.2 ha)])
  · exact fun x hx => Sigma.ext (part_eq_of_mem _ (Finset.mem_insert_self _ _) (hB hx).2)
      (heq_avoid_part_extend _ (hB hx).1 x.2 (hB hx).2)
  · exact fun P _ => P.blockProduct_eq_mul_blockProduct_avoid (P.part_mem.2 ha) _

/-- `partitionTransform_eq_sum_powerset` for the cumulant transform, with the term of the full block
`B = s` written separately.  This is the recursion used by
`partitionTransform_cumulantTransform_of_nonempty_mobius`. -/
private lemma partitionTransform_cumulantTransform_rec [CommRing R] (f : Finset α → R)
    (s : Finset α) (a : α) (ha : a ∈ s) :
    partitionTransform (cumulantTransform f) s =
      cumulantTransform f s +
        ∑ B ∈ s.powerset.filter (fun B => a ∈ B ∧ B ≠ s),
          cumulantTransform f B * partitionTransform (cumulantTransform f) (s \ B) := by
  have hfilter : (s.powerset.filter (a ∈ ·)).erase s =
      s.powerset.filter fun B => a ∈ B ∧ B ≠ s := by
    rw [← Finset.filter_ne', Finset.filter_filter]
  rw [partitionTransform_eq_sum_powerset _ ha, ← Finset.add_sum_erase _ _
    (Finset.mem_filter.2 ⟨Finset.mem_powerset_self s, ha⟩), hfilter]
  simp only [Finset.sdiff_self, partitionTransform_empty, mul_one]

/-- Möbius inversion kernel for the partition transform on nonempty carriers.

This is proved by strong induction on `|s|`.  The induction step decomposes
`partitionTransform (cumulantTransform f) s` according to the block containing a fixed element
`a ∈ s` (`partitionTransform_cumulantTransform_rec`), applies the induction hypothesis to each
proper subset `s \ B`, and finishes with the one-level Möbius identity
`cumulantTransform_add_sum_powerset`: expanding every inner `cumulantTransform` and regrouping the
resulting double sum by the partition `Q ∪ {s \ B}` gives, for each partition `T` of `s`, the
coefficient `c T + ∑_{D ∈ T.parts, a ∉ D} c (T without D)`, which is `1` exactly for
the one-block partition `⊤` and `0` otherwise (`cumulantCoefficient_sum_coarser`).  Only `⊤`
survives, contributing `f s`.

References for the informal proof and the Möbius value: Rota, *On the foundations of
combinatorial theory I. Theory of Möbius functions*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 2
(1964), and Stanley, *Enumerative Combinatorics I*, 2nd ed., Example 3.10.4.  The project
blueprint records this as the partition-inversion theorem in
`blueprint/src/chapters/renormalization.tex`, `thm:renorm:partitionInversion`. -/
private theorem partitionTransform_cumulantTransform_of_nonempty_mobius [CommRing R]
    (f : Finset α → R) {s : Finset α} (hs : s ≠ ∅) :
    partitionTransform (cumulantTransform f) s = f s := by
  -- strong induction on the cardinality of the carrier `s`
  have hP : ∀ n, ∀ s, s.card = n → s ≠ ∅ → partitionTransform (cumulantTransform f) s = f s :=
    fun n => Nat.strong_induction_on n (by
    intro n ih s hs_n hs_ne
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 hs_ne
    -- Step 1: decompose the transform by the block containing `a`
    rw [partitionTransform_cumulantTransform_rec f s a ha]
    -- Step 2: apply the induction hypothesis to every proper subset `s \ B`
    trans cumulantTransform f s +
        ∑ B ∈ s.powerset.filter (fun B => a ∈ B ∧ B ≠ s),
          cumulantTransform f B * f (s \ B)
    · rw [add_left_cancel_iff]
      refine Finset.sum_congr rfl ?_
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBp, hB_prop⟩
      have hBsub : B ⊆ s := Finset.mem_powerset.mp hBp
      -- `s \ B` is strictly smaller than `s`: the nonempty block `B` is removed
      have hBcard : (s \ B).card < n := by
        rw [← hs_n]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ ha)).2 hB_prop.1⟩)
      have h_sB_ne : s \ B ≠ ∅ := fun h =>
        hB_prop.2 (le_antisymm hBsub (Finset.sdiff_eq_empty_iff_subset.mp h))
      rw [ih (s \ B).card hBcard (s \ B) rfl h_sB_ne]
    -- Step 3: the regrouped Möbius identity collapses to `f s`
    · exact cumulantTransform_add_sum_powerset f s a ha)
  exact hP s.card s rfl hs

/-- Nonempty-set part of moment-cumulant inversion for finite partitions.

Informal proof: for `s ≠ ∅`, the partition transform of the cumulant transform is `f s`, by the
Möbius inversion on the partition lattice.  This file proves it by strong induction on `|s|`:
decomposing by the block containing a fixed element reduces the transform on `s` to the transform
on proper subsets (the induction hypothesis) plus a one-level Möbius cancellation on the interval
above each glued partition (`cumulantCoefficient_sum_coarser`), where the coefficient
`(-1)^(k-1)(k-1)!` telescopes against `(k-1)(-1)^(k-2)(k-2)!`.  Only the one-block partition `⊤`
survives, whose block product is `f s`.

References: Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
Z. Wahrscheinlichkeitstheorie verw. Gebiete 2 (1964), and Stanley, *Enumerative Combinatorics I*,
Prop. 3.10.1 for the Möbius value of the partition lattice. -/
theorem partitionTransform_cumulantTransform_of_nonempty [CommRing R] (f : Finset α → R)
    {s : Finset α} (hs : s ≠ ∅) :
    partitionTransform (cumulantTransform f) s = f s :=
  partitionTransform_cumulantTransform_of_nonempty_mobius f hs

-- The empty carrier is a self-contained edge case: the only partition is the empty one, whose
-- block product is the empty product `1`, equal to `f ∅` by the normalization hypothesis `hf`.
-- Used as the `s = ∅` branch of `partitionTransform_cumulantTransform`.
private lemma partitionTransform_cumulantTransform_empty [CommRing R] (f : Finset α → R)
    (hf : f ∅ = 1) :
    partitionTransform (cumulantTransform f) ⊥ = f ⊥ := by
  have hparts : (default : Finpartition (⊥ : Finset α)).parts = ∅ := by simp
  simpa [partitionTransform, blockProduct, hf, hparts] using Fintype.sum_unique
    (fun P : Finpartition (⊥ : Finset α) ↦ P.blockProduct (cumulantTransform f))

/-- The partition transform inverts the cumulant transform for functions normalized at the empty
set.

Informal proof: expand both transforms, regroup nested partitions by `Finpartition.bind`, and apply
Möbius inversion on the partition lattice. The Möbius function of the partition lattice on
intervals of partitions is `(-1)^(k-1)(k-1)!`, which perfectly cancels the
factorial terms in the definition of the cumulant transform.
(Source: Theory of Möbius Functions, Rota (1964),
https://link.springer.com/article/10.1007/BF01899123) -/
theorem partitionTransform_cumulantTransform [CommRing R] (f : Finset α → R)
    (hf : f ∅ = 1) :
    partitionTransform (cumulantTransform f) = f := by
  funext s
  rcases eq_or_ne s ∅ with rfl | hs
  · -- empty carrier: both transforms collapse to the single empty product, equal to `f ∅ = 1`
    exact partitionTransform_cumulantTransform_empty f hf
  · -- nonempty carrier: deferred to the Möbius-inversion identity for nonempty sets
    exact partitionTransform_cumulantTransform_of_nonempty f hs

/-- The indiscrete partition has block product `f s` on a nonempty carrier. -/
lemma blockProduct_top [CommMonoid R] {s : Finset α} (hs : s.Nonempty) (f : Finset α → R) :
    (⊤ : Finpartition s).blockProduct f = f s := by
  rw [blockProduct, parts_top hs.ne_empty, Finset.prod_singleton]

/-- Every block of a non-top partition is a proper subset of the carrier, hence smaller. -/
private lemma card_lt_card_of_mem_parts_of_ne_top {s : Finset α} (P : Finpartition s)
    {B : Finset α} (hB : B ∈ P.parts) (hP : P ≠ ⊤) :
    B.card < s.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨P.subset hB, fun hBs => hP (eq_top_of_mem_parts (hBs ▸ hB))⟩)

/-- Split the partition transform into the top partition and all lower partitions. -/
private lemma partitionTransform_eq_top_add_erase [CommSemiring R] (f : Finset α → R)
    {s : Finset α} (hs : s ≠ ∅) :
    partitionTransform f s =
      f s + ∑ P ∈ (Finset.univ.erase (⊤ : Finpartition s)), P.blockProduct f := by
  nth_rw 1 [partitionTransform, ← Finset.insert_erase (Finset.mem_univ (⊤ : Finpartition s))]
  rw [Finset.sum_insert, blockProduct_top (Finset.ne_empty_iff_nonempty.1 hs) f]
  simp

-- Triangularity step for the partition transform on a nonempty carrier: if `f` and `g` agree on
-- every strictly smaller carrier, then equality of the two transforms at `s` forces `f s = g s`.
-- The one-block partition `⊤` contributes exactly `f s` / `g s`, and the lower-order remainder
-- (sum over non-top partitions) agrees block by block by the smaller-carrier hypothesis.
private lemma eq_of_partitionTransform_eq_of_lt_card [CommRing R] {f g : Finset α → R}
    {s : Finset α} (hs : s ≠ ∅)
    (hfg : partitionTransform f s = partitionTransform g s)
    (hsub : ∀ B : Finset α, B.card < s.card → f B = g B) :
    f s = g s := by
  -- Every block of a non-top partition is a proper subset of `s` (hence smaller), so the block
  -- products of `f` and `g` agree term by term.
  have hlower :
      (∑ P ∈ (Finset.univ.erase (⊤ : Finpartition s)), P.blockProduct f) =
        ∑ P ∈ (Finset.univ.erase (⊤ : Finpartition s)), P.blockProduct g :=
    Finset.sum_congr rfl (fun P hP =>
      Finset.prod_congr rfl (fun B hB =>
        hsub B (card_lt_card_of_mem_parts_of_ne_top P hB (Finset.mem_erase.mp hP).1)))
  -- Split both transforms into the top contribution `f s`/`g s` and the (equal) remainder.
  rw [partitionTransform_eq_top_add_erase f hs,
    partitionTransform_eq_top_add_erase g hs, hlower] at hfg
  exact add_right_cancel hfg

/-- The partition transform is injective on functions with prescribed value `0` at the empty set.

Informal proof: argue by strong induction on `s.card`.  The empty case is exactly the two
normalization hypotheses.  For a nonempty carrier `s`, split the defining sum
`partitionTransform f s = ∑ P, P.blockProduct f` into the one-block partition `⊤`, whose
contribution is `f s`, and the remaining partitions.  In any non-top partition every block is a
proper subset of `s`, so the induction hypothesis identifies the block-products for `f` and `g`.
The equality of the two partition transforms then cancels the equal lower-order remainder and
leaves `f s = g s`.

This is a triangularity/injectivity argument for the zeta transform on the finite partition
poset.  It is equivalent to Möbius inversion; see Rota, *On the foundations of combinatorial
theory I. Theory of Möbius functions*, and the project blueprint theorem
`thm:renorm:partitionInversion`. -/
private theorem partitionTransform_injective_of_empty [CommRing R] {f g : Finset α → R}
    (hf : f ∅ = 0) (hg : g ∅ = 0)
    (hfg : partitionTransform f = partitionTransform g) :
    f = g := by
  -- Strong induction on the cardinality of the carrier: the empty carrier is exactly the two
  -- normalization hypotheses, and the nonempty step is the triangularity lemma.
  have hcard : ∀ n, ∀ s : Finset α, s.card = n → f s = g s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs_card
      rcases eq_or_ne s ∅ with rfl | hs
      · rw [hf, hg]
      · -- The induction hypothesis applies to every block, whose carrier is strictly smaller.
        exact eq_of_partitionTransform_eq_of_lt_card hs (congrFun hfg s)
          (fun B hBlt => ih B.card (hs_card ▸ hBlt) B rfl)
  exact funext fun s => hcard s.card s rfl

/-- The cumulant transform inverts the partition transform for functions vanishing at the empty
set.

Informal proof: apply the already-proved forward inversion to the function `partitionTransform f`.
Its value on the empty set is `1`, so
`partitionTransform (cumulantTransform (partitionTransform f)) = partitionTransform f`.  The
partition transform is triangular with leading term `f s` on each nonempty `s`; hence it is
injective among functions with value `0` at the empty set.  Since `cumulantTransform` is
conventionally `0` on the empty set and `f ∅ = 0`, this injectivity gives the result.
(Source: Theory of Möbius Functions, Rota (1964),
https://link.springer.com/article/10.1007/BF01899123) -/
theorem cumulantTransform_partitionTransform [CommRing R] (f : Finset α → R)
    (hf : f ∅ = 0) :
    cumulantTransform (partitionTransform f) = f := by
  refine partitionTransform_injective_of_empty
    (f := cumulantTransform (partitionTransform f)) (g := f) ?_ hf ?_
  · simp [cumulantTransform]
  · exact partitionTransform_cumulantTransform (partitionTransform f) (partitionTransform_empty f)

end Finpartition

end
