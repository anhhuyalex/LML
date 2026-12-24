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
public import TauCeti.Order.Partition.Pairing

/-!
# Finite-partition algebra for renormalization

This file defines the combinatorial transforms used for moments, cumulants, and Wick expansions.
It has no probability or measure-theory imports.

## Main definitions

* `Finpartition.blockProduct`: product of a block weight over the parts of a partition.
* `Finpartition.partitionTransform`: sum of block products over all partitions.
* `Finpartition.cumulantTransform`: the signed Möbius transform on set partitions.
* `Finpartition.Pairing`: a finite partition whose blocks all have cardinality two.
* `Finpartition.pairingSum`: sum of block products over pairings.

## Implementation notes

`Finpartition.IsPairing`, the lemmas on the partition into one part and the partition obtained by
adding a block are those of Tau Ceti and Mathlib. Equivalences of element types act on partitions
through `Finpartition.map`.

References:

* Mathlib's finite-partition implementation:
  <https://github.com/leanprover-community/mathlib4/blob/abb22825db7e020c94f38a007ae3fffe6c3a7532/Mathlib/Order/Partition/Finpartition.lean>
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

/-- A pairing of `s` is a finite partition of `s` into two-element blocks, that is, a finite
partition satisfying `Finpartition.IsPairing`. The property is stored unfolded so that it applies
to a block directly; `Finpartition.isPairing_iff` converts it. -/
def Pairing (s : Finset α) :=
  {P : Finpartition s // ∀ B ∈ P.parts, B.card = 2}

noncomputable instance {s : Finset α} : Fintype (Pairing s) := by
  exact Fintype.subtype
    (Finset.univ.filter fun P : Finpartition s ↦ ∀ B ∈ P.parts, B.card = 2) (by
    intro P
    simp)

/-- The sum of block products over all pairings of a finite set. -/
noncomputable def pairingSum [CommSemiring R] (f : Finset α → R) (s : Finset α) : R :=
  ∑ P : Pairing s, P.val.blockProduct f

/-- The defining formula of `pairingSum`, for rewriting. -/
theorem pairingSum_def [CommSemiring R] (f : Finset α → R) (s : Finset α) :
    pairingSum f s =
      ∑ P : Pairing s, P.val.blockProduct f := rfl

/-- The pairing sum as a sum over the partitions all of whose blocks have two elements. -/
theorem pairingSum_eq_sum_filter [CommSemiring R] (f : Finset α → R) (s : Finset α) :
    pairingSum f s =
      ∑ P : Finpartition s with ∀ B ∈ P.parts, B.card = 2, P.blockProduct f := by
  refine (Finset.sum_nbij Subtype.val (fun P _ => by simpa using P.property)
    Subtype.val_injective.injOn (fun P hP => ?_) fun _ _ => rfl)
  exact ⟨⟨P, by simpa using hP⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩

/-- A finite set of odd cardinality has no pairing. -/
theorem Pairing.isEmpty_of_odd_card {s : Finset α} (hs : Odd s.card) : IsEmpty (Pairing s) :=
  ⟨fun P => (Nat.not_even_iff_odd.2 hs) (Finpartition.isPairing_iff.2 P.property).even_card⟩

/-- In a pairing, an element has a unique distinct partner in its block.

Informal proof: this is `Finpartition.IsPairing.existsUnique_mem_part_ne`, and a block with two
elements which contains `a` and `b ≠ a` is `{a, b}`. -/
theorem Pairing.existsUnique_partner {s : Finset α} (P : Pairing s) {a : α} (ha : a ∈ s) :
    ∃! b : α, b ∈ s ∧ b ≠ a ∧ P.val.part a = {a, b} := by
  obtain ⟨b, ⟨hb, hne⟩, huniq⟩ :=
    (Finpartition.isPairing_iff.2 P.property).existsUnique_mem_part_ne ha
  refine ⟨b, ⟨P.val.part_subset a hb, hne, ?_⟩, fun c hc => huniq c ⟨by simp [hc.2.2], hc.2.1⟩⟩
  exact (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (P.val.mem_part ha) (Finset.singleton_subset_iff.2 hb))
    (by rw [Finset.card_pair hne.symm, P.property _ (P.val.part_mem.2 ha)])).symm

/-- Add a fresh two-element block to a pairing.

Informal construction: extend the underlying finpartition by the disjoint block `{a, b}`.  The old
blocks remain pairs, and the new block has cardinality two because `a ≠ b`. -/
def Pairing.insertPair {s : Finset α} (P : Pairing s) {a b : α} (hab : a ≠ b)
    (ha : a ∉ s) (hb : b ∉ s) : Pairing (insert a (insert b s)) := by
  have h_disj : Disjoint s {a, b} := by
    simp [Finset.disjoint_iff_inter_eq_empty, ha, hb]
  have h_sup : s ∪ {a, b} = insert a (insert b s) := by
    simp
  refine ⟨P.val.extend (show ({a, b} : Finset α) ≠ ∅ by simp) h_disj h_sup, ?_⟩
  intro B hB
  simp only [Finpartition.extend_parts, Finset.mem_insert] at hB
  rcases hB with (rfl | hB)
  · simp [hab]
  · exact P.property B hB

/-- The blocks of `insertPair` are the new pair together with the original blocks.

Informal proof: unfold the construction and use the `parts` theorem for
`Finpartition.extend`; freshness makes the union disjoint. -/
theorem Pairing.insertPair_parts {s : Finset α} (P : Pairing s) {a b : α} (hab : a ≠ b)
    (ha : a ∉ s) (hb : b ∉ s) :
    (P.insertPair hab ha hb).val.parts = insert {a, b} P.val.parts := by
  simp [insertPair, Finpartition.extend_parts]

/-- Change the carrier of a pairing to an equal finset. -/
noncomputable abbrev Pairing.copy {s t : Finset α} (P : Pairing s) (h : s = t) : Pairing t :=
  ⟨P.val.copy h, P.property⟩

/-- The residual pairing obtained by deleting a block `{a, b}`. -/
noncomputable def Pairing.erasePair {s : Finset α} {a b : α} (P : Pairing s)
    (h : {a, b} ∈ P.val.parts) : Pairing ((s.erase a).erase b) :=
  ⟨(P.val.avoid {a, b}).copy (by
      rw [Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase, Finset.erase_right_comm]),
    fun B hB => P.property B (Finset.mem_of_mem_erase (P.val.parts_avoid_of_mem h ▸ hB))⟩

@[simp]
lemma Pairing.erasePair_parts {s : Finset α} {a b : α} (P : Pairing s)
    (h : {a, b} ∈ P.val.parts) : (P.erasePair h).val.parts = P.val.parts.erase {a, b} :=
  P.val.parts_avoid_of_mem h

/-- Reconstruct a pairing of `s` from the partner `b` of `a` and a pairing of the residual set.

This is the inverse of `Pairing.erasePair`: it inserts the fresh block `{a, b}` into `Q` using
`Pairing.insertPair` and then changes the carrier from `insert a (insert b ((s.erase a).erase b))`
back to `s`. -/
noncomputable abbrev Pairing.insertErasedPair (s : Finset α) (a : α) (ha : a ∈ s)
    (b : {b : α // b ∈ s.erase a}) (Q : Pairing ((s.erase a).erase b.val)) : Pairing s :=
  (Q.insertPair (Finset.mem_erase.mp b.property).1.symm (by simp) (by simp)).copy (by
    -- inserting `b` recovers `s.erase a`, and inserting `a` recovers `s`
    rw [Finset.insert_erase b.property, Finset.insert_erase ha])

lemma Pairing.insertErasedPair_parts (s : Finset α) (a : α) (ha : a ∈ s)
    (b : {b : α // b ∈ s.erase a}) (Q : Pairing ((s.erase a).erase b.val)) :
    (insertErasedPair s a ha b Q).val.parts = insert {a, b.val} Q.val.parts := by
  simp [insertPair_parts]

/-- The new block of a reconstructed pairing is not a block of the residual pairing. -/
lemma Pairing.pair_notMem_parts {s : Finset α} {a b : α}
    (Q : Pairing ((s.erase a).erase b)) : {a, b} ∉ Q.val.parts := fun h => by
  simpa using Q.val.subset h (Finset.mem_insert_self a {b})

/-- The block product of a reconstructed pairing factors into the new pair and the residual. -/
lemma Pairing.blockProduct_insertErasedPair [CommMonoid R] (s : Finset α) (a : α) (ha : a ∈ s)
    (b : {b : α // b ∈ s.erase a}) (Q : Pairing ((s.erase a).erase b.val)) (f : Finset α → R) :
    (insertErasedPair s a ha b Q).val.blockProduct f = f {a, b.val} * Q.val.blockProduct f := by
  rw [Finpartition.blockProduct_def, Finpartition.blockProduct_def, insertErasedPair_parts,
    Finset.prod_insert Q.pair_notMem_parts]

/-- The partner of `a` in `P`, as an element of `s.erase a`. For a pairing of a whole finite type
this is the value at `a` of `Finpartition.IsPairing.toPerfectMatching`. -/
noncomputable def Pairing.partner {s : Finset α} {a : α} (P : Pairing s) (ha : a ∈ s) :
    {b : α // b ∈ s.erase a} :=
  ⟨(P.existsUnique_partner ha).choose, Finset.mem_erase.2
    ⟨(P.existsUnique_partner ha).choose_spec.1.2.1, (P.existsUnique_partner ha).choose_spec.1.1⟩⟩

/-- The block of an element consists of the element and its partner. -/
theorem Pairing.part_eq_pair_partner {s : Finset α} {a : α} (P : Pairing s) (ha : a ∈ s) :
    P.val.part a = {a, (P.partner ha : α)} :=
  (P.existsUnique_partner ha).choose_spec.1.2.2

/-- The partner of `a` is different from `a`. -/
theorem Pairing.partner_ne {s : Finset α} {a : α} (P : Pairing s) (ha : a ∈ s) :
    (P.partner ha : α) ≠ a :=
  (Finset.mem_erase.1 (P.partner ha).property).1

/-- An element and its partner form a block. -/
theorem Pairing.partner_mem_parts {s : Finset α} {a : α} (P : Pairing s) (ha : a ∈ s) :
    {a, (P.partner ha : α)} ∈ P.val.parts :=
  P.part_eq_pair_partner ha ▸ P.val.part_mem.2 ha

/-- If `{a, b}` is a block, then `b` is the partner of `a`. -/
theorem Pairing.partner_eq_of_mem_parts {s : Finset α} {a b : α} (P : Pairing s) (ha : a ∈ s)
    (h : {a, b} ∈ P.val.parts) : (P.partner ha : α) = b := by
  have hb : (P.partner ha : α) ∈ ({a, b} : Finset α) := by
    rw [← P.val.part_eq_of_mem h (Finset.mem_insert_self a {b}), P.part_eq_pair_partner ha]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact Finset.mem_singleton.1 ((Finset.mem_insert.1 hb).resolve_left (P.partner_ne ha))

/-- Taking the partner is an involution. -/
theorem Pairing.partner_partner {s : Finset α} {a : α} (P : Pairing s) (ha : a ∈ s)
    (hb : (P.partner ha : α) ∈ s) : (P.partner hb : α) = a :=
  P.partner_eq_of_mem_parts hb (Finset.pair_comm a _ ▸ P.partner_mem_parts ha)

/-- The blocks of a pairing are the pairs formed by the elements and their partners. -/
theorem Pairing.parts_eq_image_partner {s : Finset α} (P : Pairing s) :
    P.val.parts = s.attach.image fun a => {a.val, (P.partner a.property : α)} := by
  ext B
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < B.card by rw [P.property B hB]; omega)
    have has : a ∈ s := P.val.subset hB ha
    exact Finset.mem_image.2 ⟨⟨a, has⟩, Finset.mem_attach _ _,
      P.val.eq_of_mem_parts (P.partner_mem_parts has) hB (Finset.mem_insert_self _ _) ha⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hB
    exact P.partner_mem_parts a.property

/-- A fixed point free involution of `s` is the partner map of a pairing of `s`. -/
theorem Pairing.exists_partner_eq {s : Finset α} {f : α → α} (hmaps : ∀ a ∈ s, f a ∈ s)
    (hff : ∀ a ∈ s, f (f a) = a) (hne : ∀ a ∈ s, f a ≠ a) :
    ∃ P : Pairing s, ∀ a (ha : a ∈ s), (P.partner ha : α) = f a := by
  have hmem : ∀ a ∈ s, ∀ b ∈ s, a ∈ ({b, f b} : Finset α) → ({b, f b} : Finset α) = {a, f a} := by
    intro a _ b hb h
    rcases Finset.mem_insert.1 h with rfl | h
    · rfl
    · rw [Finset.mem_singleton.1 h, hff b hb, Finset.pair_comm]
  set Q : Finpartition s := Finpartition.ofExistsUnique (s.image fun a => {a, f a})
    (fun B hB => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hB
      exact Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hmaps a ha)))
    (fun a ha => ⟨{a, f a},
      ⟨Finset.mem_image_of_mem _ ha, Finset.mem_insert_self _ _⟩, fun B ⟨hB, haB⟩ => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
        exact hmem a ha b hb haB⟩)
    (fun h => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      exact (Finset.insert_nonempty _ _).ne_empty ha) with hQ
  have hQp : ∀ B ∈ Q.parts, B.card = 2 := fun B hB => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hB
    exact Finset.card_pair (hne a ha).symm
  exact ⟨⟨Q, hQp⟩, fun a ha =>
    Pairing.partner_eq_of_mem_parts ⟨Q, hQp⟩ ha (Finset.mem_image_of_mem _ ha)⟩

/-- Pairings of equal sets with the same blocks are heterogeneously equal. -/
private lemma Pairing.heq_of_parts_eq {s t : Finset α} (h : s = t) {P : Pairing s} {Q : Pairing t}
    (hparts : P.val.parts = Q.val.parts) : P ≍ Q := by
  subst h
  exact heq_of_eq (Subtype.ext (Finpartition.ext hparts))

/-- A pairing of `s` is determined by the partner `b` of `a` and the residual pairing.

`toFun` deletes the block containing `a` (via `Pairing.erasePair`), and `invFun` reconstructs it
(via `Pairing.insertErasedPair`).  The two maps are inverse because the block containing `a` is
unique. -/
noncomputable def Pairing.eraseEquiv (s : Finset α) (a : α) (ha : a ∈ s) :
    Pairing s ≃ Σ b : {b : α // b ∈ s.erase a}, Pairing ((s.erase a).erase b) where
  toFun P := ⟨P.partner ha, P.erasePair (P.partner_mem_parts ha)⟩
  invFun x := Pairing.insertErasedPair s a ha x.1 x.2
  left_inv P := Subtype.ext (Finpartition.ext (by
    rw [insertErasedPair_parts, erasePair_parts, Finset.insert_erase (P.partner_mem_parts ha)]))
  right_inv x := by
    obtain ⟨b, Q⟩ := x
    -- the partner of `a` in the reconstructed pairing is `b`
    have hpartner : (insertErasedPair s a ha b Q).partner ha = b :=
      Subtype.ext (partner_eq_of_mem_parts _ ha
        (by rw [insertErasedPair_parts]; exact Finset.mem_insert_self _ _))
    refine Sigma.ext hpartner ?_
    -- the residual pairing has the blocks of `Q`
    have hset : (s.erase a).erase ((insertErasedPair s a ha b Q).partner ha).val =
        (s.erase a).erase b.val := by rw [hpartner]
    refine Pairing.heq_of_parts_eq hset ?_
    rw [erasePair_parts, hpartner, insertErasedPair_parts, Finset.erase_insert Q.pair_notMem_parts]

/-- Auxiliary form of the recursive decomposition of pairings by a distinguished element.

Informal proof: send a pairing `P` of `s` to the unique partner `b` of `a` in `P`
(together with `b ∈ s.erase a`) and to the residual pairing obtained by deleting the block
`{a, b}`.  The inverse sends a partner `b ∈ s.erase a` and a residual pairing of
`(s.erase a).erase b` to the pairing obtained by adjoining the fresh block `{a, b}`; the
freshness hypotheses required by `Pairing.insertPair` are immediate from membership in the erased
set.  Under the resulting equivalence `Pairing.eraseEquiv`, `Pairing.insertErasedPair_parts`
identifies the parts as `insert {a, b} Q.1.parts`, so the block product factors as
`f {a, b} * Q.val.blockProduct f`.  Reindexing the finite sum over the equivalence and using
`Finset.mul_sum` gives the displayed identity.

This is the standard "choose the partner of a fixed vertex" recursion for perfect matchings;
see the proof of the recurrence for perfect matchings of a complete graph at
<https://en.wikipedia.org/wiki/Perfect_matching>. -/
theorem pairingSum_erase_aux {R : Type*} [CommSemiring R] (f : Finset α → R)
    (s : Finset α) {a : α} (ha : a ∈ s) :
    pairingSum f s =
      ∑ b ∈ s.erase a, f {a, b} * pairingSum f ((s.erase a).erase b) := by
  -- Step 1: reindex the pairing sum along the erase equivalence
  calc
    pairingSum f s = ∑ P : Pairing s, P.val.blockProduct f := rfl
    _ = ∑ x : Σ b : {b : α // b ∈ s.erase a}, Pairing ((s.erase a).erase b),
          ((Pairing.eraseEquiv s a ha).symm x).val.blockProduct f :=
      ((Pairing.eraseEquiv s a ha).symm.sum_comp (fun P : Pairing s ↦ P.val.blockProduct f)).symm
    _ = ∑ b : {b : α // b ∈ s.erase a},
          ∑ Q : Pairing ((s.erase a).erase b), f {a, b.val} * Q.val.blockProduct f := by
      -- the block product of the reconstructed pairing splits over the fresh block
      have hsummand :
          ∀ x : Σ b : {b : α // b ∈ s.erase a}, Pairing ((s.erase a).erase b),
            ((Pairing.eraseEquiv s a ha).symm x).val.blockProduct f =
              f {a, x.1.val} * x.2.val.blockProduct f := fun x =>
        Pairing.blockProduct_insertErasedPair s a ha x.1 x.2 f
      simp only [hsummand]
      exact Fintype.sum_sigma
        (fun x : Σ b : {b : α // b ∈ s.erase a}, Pairing ((s.erase a).erase b) ↦
          f {a, x.1.val} * x.2.val.blockProduct f)
    _ = ∑ b ∈ s.erase a, f {a, b} * pairingSum f ((s.erase a).erase b) := by
      -- reindex the subtype-indexed sum as a bounded sum over `s.erase a`
      rw [Finset.sum_coe_sort (s.erase a) (fun b : α ↦ (∑ Q : Pairing ((s.erase a).erase b),
        f {a, b} * Q.val.blockProduct f))]
      -- unfold `pairingSum` on the right and factor `f {a, b}` out of each inner sum
      simp [pairingSum, Finset.mul_sum]

/-- Decompose the pairing sum by choosing the partner of a distinguished element.

Informal proof: Every perfect matching of `s` pairs a distinguished element `a ∈ s` with a unique
element `b ∈ s \ {a}`. Thus, the sum over all pairings of `s` equals the sum over all `b ∈ s \ {a}`
of the block weight `f {a, b}` multiplied by the sum over all pairings of `s \ {a, b}`.
This formalizes the recursive structure of perfect matchings.
(Source: Perfect matching, Wikipedia, https://en.wikipedia.org/wiki/Perfect_matching) -/
theorem pairingSum_erase {R : Type*} [CommSemiring R] (f : Finset α → R)
    (s : Finset α) {a : α} (ha : a ∈ s) :
    pairingSum f s =
      ∑ b ∈ s.erase a, f {a, b} * pairingSum f ((s.erase a).erase b) :=
  pairingSum_erase_aux f s ha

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

/-- The partition transform commutes with reindexing by an equivalence.

Informal proof: `mapEquiv e` is a bijection on partitions, and
`blockProduct_mapEquiv` identifies corresponding summands. -/
theorem partitionTransform_map [DecidableEq β] [CommSemiring R] (e : α ≃ β)
    (f : Finset β → R) (s : Finset α) :
    partitionTransform f (s.map e.toEmbedding) =
      partitionTransform (fun B ↦ f (B.map e.toEmbedding)) s := by
  simp_rw [partitionTransform]
  exact (mapEquivEquiv e s).sum_comp (fun Q ↦ Q.blockProduct f) ▸ (by
    apply Finset.sum_congr rfl
    intro P _
    exact blockProduct_mapEquiv e P f)

/-- The cumulant transform commutes with reindexing by an equivalence.

Informal proof: use the same partition bijection as `partitionTransform_map`; it preserves the
number of blocks, hence also `cumulantCoefficient`. -/
theorem cumulantTransform_map [DecidableEq β] [CommRing R] (e : α ≃ β)
    (f : Finset β → R) (s : Finset α) :
    cumulantTransform f (s.map e.toEmbedding) =
      cumulantTransform (fun B ↦ f (B.map e.toEmbedding)) s := by
  by_cases h : s = ∅
  · simp [cumulantTransform, h]
  · have h' : s.map e.toEmbedding ≠ ∅ := by simp [h]
    simp only [cumulantTransform, h, h', ↓reduceIte]
    exact (mapEquivEquiv e s).sum_comp (fun Q ↦ cumulantCoefficient Q * Q.blockProduct f) ▸ (by
      apply Finset.sum_congr rfl
      intro P _
      have card_eq : ((mapEquivEquiv e s) P).parts.card = P.parts.card := by
        change (mapEquiv e P).parts.card = P.parts.card
        rw [parts_mapEquiv, Finset.card_map]
      congr 1
      · change (-1 : R) ^ (((mapEquivEquiv e s) P).parts.card - 1) *
          (((mapEquivEquiv e s) P).parts.card - 1).factorial = _
        rw [card_eq]
        rfl
      · exact blockProduct_mapEquiv e P f)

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
  rw [ite_eq_right hT, Finset.sum_congr rfl hsummand, Finset.sum_const, hfilter,
    Finset.card_erase_of_mem (T.part_mem.2 ha), hk, cumulantCoefficient, hk]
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

/-- The regrouping identity behind the Möbius inversion.

Expanding every `cumulantTransform` in `K f s + Σ_{B ⊊ s, a ∈ B} K f B * f (s \ B)` and
reindexing the second double sum by the partition `T` of `s` obtained by adding the block `s \ B`
yields, for each partition `T` of `s`, the coefficient
`c T + Σ_{D ∈ T.parts, a ∉ D} c (T without D)`, which is `1` for `T = ⊤` and `0` otherwise
(`cumulantCoefficient_sum_coarser`).  Only the one-block partition survives. -/
private lemma sum_block_cumulant [CommRing R] (f : Finset α → R) (s : Finset α) (a : α)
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
  rw [hK ha, hexpand, sum_sigma_extend_sdiff f s a ha, Finset.sum_sigma, ← Finset.sum_add_distrib]
  -- the coefficient of `T.blockProduct f` is `1` for `T = ⊤` and `0` otherwise
  have hcoeff (T : Finpartition s) : cumulantCoefficient T * T.blockProduct f +
      ∑ D ∈ T.parts with a ∉ D, cumulantCoefficient (T.avoid D) * T.blockProduct f =
        if T = ⊤ then T.blockProduct f else 0 := by
    rw [← Finset.sum_mul, ← add_mul, cumulantCoefficient_sum_coarser s a ha T, ite_mul, one_mul,
      zero_mul]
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

/-- The partition transform of the cumulant transform decomposes by the block containing `a`.

This is the induction step of the Möbius-inversion proof: a partition of `s` is determined by the
block `B` containing `a` and the induced partition of the complement `s \ B`, so the transform on
`s` splits into the `a`-block contribution times the transform on the complement.  Splitting off
the full block `B = s` (whose complement transform is `1`) yields the recursion used by
`partitionTransform_cumulantTransform_of_nonempty_mobius`. -/
private lemma partitionTransform_cumulantTransform_rec [CommRing R] (f : Finset α → R)
    (s : Finset α) (a : α) (ha : a ∈ s) :
    partitionTransform (cumulantTransform f) s =
      cumulantTransform f s +
        ∑ B ∈ s.powerset.filter (fun B => a ∈ B ∧ B ≠ s),
          cumulantTransform f B * partitionTransform (cumulantTransform f) (s \ B) := by
  let t : Finset (Finset α) := s.powerset.filter (fun B => a ∈ B)
  have hstep1 :
      partitionTransform (cumulantTransform f) s =
        ∑ B ∈ t, cumulantTransform f B * partitionTransform (cumulantTransform f) (s \ B) := by
    calc
      partitionTransform (cumulantTransform f) s
          = ∑ P : Finpartition s, P.blockProduct (cumulantTransform f) := rfl
      _ = ∑ x ∈ t.sigma (fun B => (Finset.univ : Finset (Finpartition (s \ B)))),
            cumulantTransform f x.1 * x.2.blockProduct (cumulantTransform f) := by
        -- reindex along the bijection `P ↦ (P.part a, avoid ...)`
        rw [← Finset.sum_bij' (s := Finset.univ) (t := t.sigma (fun B => Finset.univ))
          (i := fun P _ => ⟨P.part a, P.avoid (P.part a)⟩)
          (j := fun x hx => x.2.extend (b := x.1)
            (Finset.ne_empty_iff_nonempty.2
              ⟨a, (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2⟩) disjoint_sdiff_self_left
            (Finset.sdiff_union_of_subset
              (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).1)))]
        · -- membership of the forward image in the sigma finset
          exact fun P _ => Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (P.part_subset a), P.mem_part ha⟩, Finset.mem_univ _⟩
        · -- membership of the backward image in the partition finset
          exact fun _ _ => Finset.mem_univ _
        · -- deleting then reinserting the block containing `a` recovers `P`
          exact fun P _ => Finpartition.ext (by
            rw [extend_parts, P.parts_avoid_of_mem (P.part_mem.2 ha),
              Finset.insert_erase (P.part_mem.2 ha)])
        · -- inserting then deleting recovers `⟨B, Q⟩`
          intro x hx
          rcases x with ⟨B, Q⟩
          have hBne : B ≠ ∅ := Finset.ne_empty_iff_nonempty.2
            ⟨a, (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2⟩
          have hBsub : B ⊆ s :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).1
          have hBa : a ∈ B := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
          exact Sigma.ext (part_eq_of_mem _ (Finset.mem_insert_self _ _) hBa)
            (heq_avoid_part_extend hBne hBsub Q hBa)
        · -- the block products match: `P.blockProduct = K f (P.part a) * residual product`
          exact fun P _ => P.blockProduct_eq_mul_blockProduct_avoid (P.part_mem.2 ha) _
      _ = ∑ B ∈ t, cumulantTransform f B * partitionTransform (cumulantTransform f) (s \ B) := by
        -- convert the sigma sum over `B ∈ t` into the double sum
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl ?_
        intro B hB
        simp [partitionTransform, Finset.mul_sum]
  -- Step 2: split off the `B = s` summand, whose complement transform is `1`
  calc
    partitionTransform (cumulantTransform f) s
        = ∑ B ∈ t,
            cumulantTransform f B * partitionTransform (cumulantTransform f) (s \ B) := hstep1
    _ = cumulantTransform f s + ∑ B ∈ t.erase s,
          cumulantTransform f B * partitionTransform (cumulantTransform f) (s \ B) := by
      -- `t = insert s (t.erase s)`, and the `B = s` summand is `K f s * S ∅ = K f s`
      nth_rw 1 [← Finset.insert_erase (show s ∈ t by simp [t, ha])]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      congr 1
      simp [partitionTransform_empty]
    _ = cumulantTransform f s +
          ∑ B ∈ s.powerset.filter (fun B => a ∈ B ∧ B ≠ s),
            cumulantTransform f B * partitionTransform (cumulantTransform f) (s \ B) := by
      congr 1
      -- `t.erase s` is exactly the filter with the extra condition `B ≠ s`
      rw [show t.erase s = s.powerset.filter (fun B => a ∈ B ∧ B ≠ s) by
        ext B
        by_cases hBs : B = s <;> simp [t, hBs, ha]]

/-- Möbius inversion kernel for the partition transform on nonempty carriers.

This is proved by strong induction on `|s|`.  The induction step decomposes
`partitionTransform (cumulantTransform f) s` according to the block containing a fixed element
`a ∈ s` (`partitionTransform_cumulantTransform_rec`), applies the induction hypothesis to each
proper subset `s \ B`, and finishes with the one-level Möbius identity
`sum_block_cumulant`: expanding every inner `cumulantTransform` and regrouping the resulting
double sum by the partition `Q ∪ {s \ B}` gives, for each partition `T` of `s`, the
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
    · exact sum_block_cumulant f s a ha)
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

section TracePairMatching

variable {A B : Finset α}

/-- A partial matching between the blocks of two finpartitions `π` and `σ`: a chosen subset `S` of
`π`'s blocks, a chosen subset `T` of `σ`'s blocks, and a bijection pairing them up.

This is the reusable "trace restriction / partial-matching fiber equivalence" API called for in
`cumulantTransform_tracePair_partialMatching_regrouping`'s docstring: `Matching.glue` reconstructs a
finpartition of `A ∪ B` from a pair of trace partitions and a matching between their blocks, and
`Matching.ofFinpartition` / `Matching.glue_ofFinpartition` (below) show this is (one half of) an
equivalence with `Finpartition (A ∪ B)`. -/
structure Matching (π : Finpartition A) (σ : Finpartition B) where
  /-- The chosen subset of `π`'s blocks that participate in the matching. -/
  S : Finset (Finset α)
  /-- The chosen subset of `σ`'s blocks that participate in the matching. -/
  T : Finset (Finset α)
  hS : S ⊆ π.parts
  hT : T ⊆ σ.parts
  /-- The bijection pairing each matched `π`-block in `S` with a `σ`-block in `T`. -/
  e : {p // p ∈ S} ≃ {q // q ∈ T}

namespace Matching

/-- The symmetric matching swapping the two partitions. -/
def symm {A B : Finset α} {π : Finpartition A} {σ : Finpartition B}
    (M : Matching π σ) : Matching σ π where
  S := M.T
  T := M.S
  hS := M.hT
  hT := M.hS
  e := M.e.symm

@[simp] lemma symm_S {A B : Finset α} {π : Finpartition A} {σ : Finpartition B}
    (M : Matching π σ) : M.symm.S = M.T := rfl
@[simp] lemma symm_T {A B : Finset α} {π : Finpartition A} {σ : Finpartition B}
    (M : Matching π σ) : M.symm.T = M.S := rfl
@[simp] lemma symm_e {A B : Finset α} {π : Finpartition A} {σ : Finpartition B}
    (M : Matching π σ) : M.symm.e = M.e.symm := rfl

end Matching

/-- If `p ⊆ A` and `q ⊆ B` for disjoint `A`, `B`, then `p ∪ q` meets `A` exactly in `p`. -/
lemma union_inter_left_of_subset {p q : Finset α} (hAB : Disjoint A B) (hp : p ⊆ A)
    (hq : q ⊆ B) : (p ∪ q) ∩ A = p := by
  apply Finset.Subset.antisymm
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyU, hyA⟩
    rcases Finset.mem_union.mp hyU with hyp | hyq
    · exact hyp
    · exact absurd hyA (Finset.disjoint_left.mp hAB.symm (hq hyq))
  · intro y hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hy, hp hy⟩

/-- If `p ⊆ A` and `q ⊆ B` for disjoint `A`, `B`, then `p ∪ q` meets `B` exactly in `q`. -/
lemma union_inter_right_of_subset {p q : Finset α} (hAB : Disjoint A B) (hp : p ⊆ A)
    (hq : q ⊆ B) : (p ∪ q) ∩ B = q := by
  rw [Finset.union_comm]
  exact union_inter_left_of_subset hAB.symm hq hp

namespace Matching

variable {π : Finpartition A} {σ : Finpartition B}

/-- The blocks of the glued partition: unmatched blocks of `π`, unmatched blocks of `σ`, and the
unions of matched pairs. -/
def glueParts (M : Matching π σ) : Finset (Finset α) :=
  (π.parts \ M.S) ∪ (σ.parts \ M.T) ∪ (M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val))

lemma subset_of_mem_glueParts (M : Matching π σ) {p : Finset α} (hp : p ∈ M.glueParts) :
    p ⊆ A ∪ B := by
  simp only [glueParts, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_attach, true_and] at hp
  rcases hp with (⟨hp, _⟩ | ⟨hp, _⟩) | ⟨s, rfl⟩
  · exact (π.subset hp).trans Finset.subset_union_left
  · exact (σ.subset hp).trans Finset.subset_union_right
  · exact Finset.union_subset_union (π.subset (M.hS s.property)) (σ.subset (M.hT (M.e s).property))

lemma empty_notMem_glueParts (M : Matching π σ) : ∅ ∉ M.glueParts := by
  intro hmem
  rw [glueParts, Finset.mem_union, Finset.mem_union] at hmem
  rcases hmem with (hmem | hmem) | hmem
  · exact π.ne_empty (Finset.mem_sdiff.mp hmem).1 rfl
  · exact σ.ne_empty (Finset.mem_sdiff.mp hmem).1 rfl
  · obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
    have hne : ((s.val : Finset α) ∪ (M.e s).val).Nonempty :=
      Finset.Nonempty.mono Finset.subset_union_left (π.nonempty_of_mem_parts (M.hS s.property))
    exact hne.ne_empty hs

/-- Every point of `A ∪ B` lies in exactly one block of the glued matching.

Informal proof: for `x ∈ A`, its unique `π`-block `π.part x` is either matched (in `M.S`) or not.
If matched to `q := M.e ⟨π.part x, _⟩`, the merged block `π.part x ∪ q` is the unique witness: any
other candidate block containing `x` would, by case analysis on which of the three parts of
`glueParts` it comes from, have to equal `π.part x` (contradicting membership in the erased part)
or lie in `B` (contradicting `x ∈ A` and `Disjoint A B`) or come from a different matched pair
whose `π`-side must equal `π.part x` by uniqueness of `Finpartition.part`, forcing equality of
the pairs by injectivity of `M.e`. If unmatched, `π.part x` itself is the unique witness by the
symmetric argument. The case `x ∈ B` is symmetric, using `M.e.symm`. -/
lemma existsUnique_mem_glueParts (M : Matching π σ) (hAB : Disjoint A B) :
    ∀ x ∈ A ∪ B, ∃! t, t ∈ M.glueParts ∧ x ∈ t := by
  intro x hx
  rcases Finset.mem_union.mp hx with hxA | hxB
  · -- `x ∈ A`: work with the block of `π` containing `x`.
    have hxB' : x ∉ B := Finset.disjoint_left.mp hAB hxA
    have hp0_mem : π.part x ∈ π.parts := π.part_mem.2 hxA
    have hp0_x : x ∈ π.part x := π.mem_part hxA
    by_cases hp0S : π.part x ∈ M.S
    · -- the block is matched: the merged block is the unique witness
      set s0 : {p // p ∈ M.S} := ⟨π.part x, hp0S⟩ with hs0_def
      refine ⟨s0.val ∪ (M.e s0).val,
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s0, Finset.mem_attach _ s0, rfl⟩),
          Finset.mem_union_left _ hp0_x⟩, ?_⟩
      rintro t' ⟨ht', hxt'⟩
      rw [glueParts, Finset.mem_union, Finset.mem_union] at ht'
      rcases ht' with (ht' | ht') | ht'
      · have heq : π.part x = t' := π.part_eq_of_mem (Finset.mem_sdiff.mp ht').1 hxt'
        exact absurd (heq ▸ hp0S) (Finset.mem_sdiff.mp ht').2
      · exact absurd (σ.subset (Finset.mem_sdiff.mp ht').1 hxt') hxB'
      · obtain ⟨s1, -, hs1⟩ := Finset.mem_image.mp ht'
        have hx_notin : x ∉ (M.e s1).val := fun h => hxB' (σ.subset (M.hT (M.e s1).property) h)
        have hx_s1 : x ∈ s1.val := (Finset.mem_union.mp (hs1 ▸ hxt')).resolve_right hx_notin
        have hp0_eq : π.part x = s1.val := π.part_eq_of_mem (M.hS s1.property) hx_s1
        have hs1_eq : s1 = s0 := Subtype.ext hp0_eq.symm
        rw [← hs1, hs1_eq]
    · -- the block is unmatched: it is itself the unique witness
      refine ⟨π.part x,
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hp0_mem, hp0S⟩)), hp0_x⟩, ?_⟩
      rintro t' ⟨ht', hxt'⟩
      rw [glueParts, Finset.mem_union, Finset.mem_union] at ht'
      rcases ht' with (ht' | ht') | ht'
      · exact (π.part_eq_of_mem (Finset.mem_sdiff.mp ht').1 hxt').symm
      · exact absurd (σ.subset (Finset.mem_sdiff.mp ht').1 hxt') hxB'
      · obtain ⟨s1, -, hs1⟩ := Finset.mem_image.mp ht'
        have hx_notin : x ∉ (M.e s1).val := fun h => hxB' (σ.subset (M.hT (M.e s1).property) h)
        have hx_s1 : x ∈ s1.val := (Finset.mem_union.mp (hs1 ▸ hxt')).resolve_right hx_notin
        have hp0_eq : π.part x = s1.val := π.part_eq_of_mem (M.hS s1.property) hx_s1
        exact absurd (hp0_eq ▸ s1.property) hp0S
  · -- `x ∈ B`: symmetric, working with the block of `σ` containing `x` and `M.e.symm`.
    have hxA' : x ∉ A := fun h => Finset.disjoint_left.mp hAB h hxB
    have hq0_mem : σ.part x ∈ σ.parts := σ.part_mem.2 hxB
    have hq0_x : x ∈ σ.part x := σ.mem_part hxB
    by_cases hq0T : σ.part x ∈ M.T
    · set t0 : {q // q ∈ M.T} := ⟨σ.part x, hq0T⟩ with ht0_def
      refine ⟨(M.e.symm t0).val ∪ t0.val,
        ⟨Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨M.e.symm t0, Finset.mem_attach _ _, by simp⟩),
          Finset.mem_union_right _ hq0_x⟩, ?_⟩
      rintro t' ⟨ht', hxt'⟩
      rw [glueParts, Finset.mem_union, Finset.mem_union] at ht'
      rcases ht' with (ht' | ht') | ht'
      · exact absurd (π.subset (Finset.mem_sdiff.mp ht').1 hxt') hxA'
      · have heq : σ.part x = t' := σ.part_eq_of_mem (Finset.mem_sdiff.mp ht').1 hxt'
        exact absurd (heq ▸ hq0T) (Finset.mem_sdiff.mp ht').2
      · obtain ⟨s1, -, hs1⟩ := Finset.mem_image.mp ht'
        have hx_notin : x ∉ s1.val := fun h => hxA' (π.subset (M.hS s1.property) h)
        have hx_e : x ∈ (M.e s1).val := (Finset.mem_union.mp (hs1 ▸ hxt')).resolve_left hx_notin
        have hq0_eq : σ.part x = (M.e s1).val := σ.part_eq_of_mem (M.hT (M.e s1).property) hx_e
        have hs1_eq : s1 = M.e.symm t0 := by
          apply M.e.injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext hq0_eq.symm
        rw [← hs1, hs1_eq, Equiv.apply_symm_apply]
    · refine ⟨σ.part x,
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hq0_mem, hq0T⟩)), hq0_x⟩, ?_⟩
      rintro t' ⟨ht', hxt'⟩
      rw [glueParts, Finset.mem_union, Finset.mem_union] at ht'
      rcases ht' with (ht' | ht') | ht'
      · exact absurd (π.subset (Finset.mem_sdiff.mp ht').1 hxt') hxA'
      · exact (σ.part_eq_of_mem (Finset.mem_sdiff.mp ht').1 hxt').symm
      · obtain ⟨s1, -, hs1⟩ := Finset.mem_image.mp ht'
        have hx_notin : x ∉ s1.val := fun h => hxA' (π.subset (M.hS s1.property) h)
        have hx_e : x ∈ (M.e s1).val := (Finset.mem_union.mp (hs1 ▸ hxt')).resolve_left hx_notin
        have hq0_eq : σ.part x = (M.e s1).val := σ.part_eq_of_mem (M.hT (M.e s1).property) hx_e
        exact absurd (hq0_eq ▸ (M.e s1).property) hq0T

/-- Glue a matching between the blocks of `π` and `σ` into a finpartition of `A ∪ B`, merging each
matched pair of blocks into a single block and keeping unmatched blocks as they are. -/
def glue (M : Matching π σ) (hAB : Disjoint A B) : Finpartition (A ∪ B) :=
  Finpartition.ofExistsUnique M.glueParts (fun _ hp => M.subset_of_mem_glueParts hp)
    (M.existsUnique_mem_glueParts hAB) M.empty_notMem_glueParts

@[simp] lemma glue_parts (M : Matching π σ) (hAB : Disjoint A B) :
    (M.glue hAB).parts = M.glueParts := rfl

lemma card_T_eq_card_S (M : Matching π σ) : M.T.card = M.S.card := by
  simpa using Fintype.card_congr M.e.symm

lemma injOn_mergeMap (M : Matching π σ) (hAB : Disjoint A B) :
    Set.InjOn (fun s : {p // p ∈ M.S} => (s.val : Finset α) ∪ (M.e s).val) Set.univ := by
  intro s1 _ s2 _ h
  simp only at h
  have h1 : ((s1.val : Finset α) ∪ (M.e s1).val) ∩ A = s1.val :=
    union_inter_left_of_subset hAB (π.subset (M.hS s1.property)) (σ.subset (M.hT (M.e s1).property))
  have h2 : ((s2.val : Finset α) ∪ (M.e s2).val) ∩ A = s2.val :=
    union_inter_left_of_subset hAB (π.subset (M.hS s2.property)) (σ.subset (M.hT (M.e s2).property))
  exact Subtype.ext (h1 ▸ h2 ▸ (h ▸ rfl : ((s1.val : Finset α) ∪ (M.e s1).val) ∩ A
    = ((s2.val : Finset α) ∪ (M.e s2).val) ∩ A))

/-- The unmatched `π`-blocks and unmatched `σ`-blocks are disjoint (as elements of the glued
partition), since they lie on the disjoint sides `A`, `B` of the cut. -/
lemma disjoint_leftUnmatched_rightUnmatched (M : Matching π σ) (hAB : Disjoint A B) :
    Disjoint (π.parts \ M.S) (σ.parts \ M.T) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  have htA : t ⊆ A := π.subset (Finset.mem_sdiff.mp ht).1
  have htB : t ⊆ B := σ.subset (Finset.mem_sdiff.mp ht').1
  exact π.ne_empty (Finset.mem_sdiff.mp ht).1
    (Finset.subset_empty.mp (fun y hy => absurd (htB hy) (Finset.disjoint_left.mp hAB (htA hy))))

/-- Every merged block meets both `A` and `B`, in the matched `π`- and `σ`-block respectively. -/
lemma merged_inter_nonempty (M : Matching π σ) (hAB : Disjoint A B) {t : Finset α}
    (ht : t ∈ M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val)) :
    (t ∩ A).Nonempty ∧ (t ∩ B).Nonempty := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht
  rw [union_inter_left_of_subset hAB (π.subset (M.hS s.property))
      (σ.subset (M.hT (M.e s).property)),
    union_inter_right_of_subset hAB (π.subset (M.hS s.property)) (σ.subset (M.hT (M.e s).property))]
  exact ⟨π.nonempty_of_mem_parts (M.hS s.property), σ.nonempty_of_mem_parts (M.hT (M.e s).property)⟩

/-- No unmatched block coincides with a merged block: a merged block meets both sides of the cut,
while an unmatched block lies entirely on one side. -/
lemma disjoint_unmatched_merged (M : Matching π σ) (hAB : Disjoint A B) :
    Disjoint ((π.parts \ M.S) ∪ (σ.parts \ M.T))
      (M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val)) := by
  rw [Finset.disjoint_union_left, Finset.disjoint_left, Finset.disjoint_left]
  refine ⟨fun t ht ht' => ?_, fun t ht ht' => ?_⟩
  · obtain ⟨x, hx⟩ := (M.merged_inter_nonempty hAB ht').2
    exact (Finset.disjoint_left.mp hAB) (π.subset (Finset.mem_sdiff.mp ht).1
      (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2
  · obtain ⟨x, hx⟩ := (M.merged_inter_nonempty hAB ht').1
    exact (Finset.disjoint_left.mp hAB) (Finset.mem_inter.mp hx).2
      (σ.subset (Finset.mem_sdiff.mp ht).1 (Finset.mem_inter.mp hx).1)

/-- The glued partition has `p + q - m` blocks, where `p = |π.parts|`, `q = |σ.parts|`, and
`m = M.S.card` is the number of glued pairs: the `m` matched pairs merge into `m` blocks, and
`p - m`, `q - m` blocks remain unmatched on each side. -/
lemma card_glueParts (M : Matching π σ) (hAB : Disjoint A B) :
    M.glueParts.card = π.parts.card + σ.parts.card - M.S.card := by
  have hcard : M.glueParts.card = (π.parts \ M.S).card + (σ.parts \ M.T).card +
      (M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val)).card := by
    rw [glueParts, Finset.card_union_of_disjoint (M.disjoint_unmatched_merged hAB),
      Finset.card_union_of_disjoint (M.disjoint_leftUnmatched_rightUnmatched hAB)]
  rw [hcard, Finset.card_sdiff_of_subset (M.hS), Finset.card_sdiff_of_subset (M.hT),
    Finset.card_image_of_injOn (fun s1 hs1 s2 hs2 h => M.injOn_mergeMap hAB (Set.mem_univ s1)
      (Set.mem_univ s2) h),
    Finset.card_attach]
  have hSle : M.S.card ≤ π.parts.card := Finset.card_le_card M.hS
  have hTle : M.T.card ≤ σ.parts.card := Finset.card_le_card M.hT
  have hTS : M.T.card = M.S.card := M.card_T_eq_card_S
  omega

/-- The block product of the glued partition factors as the product of the block products of `π`
and `σ`, provided matched pairs multiply correctly (`hmul`). -/
lemma blockProduct_glue {R : Type*} [CommMonoid R] (M : Matching π σ) (hAB : Disjoint A B)
    (f : Finset α → R)
    (hmul : ∀ s : {p // p ∈ M.S}, f ((s.val : Finset α) ∪ (M.e s).val) = f s.val * f (M.e s).val) :
    (M.glue hAB).blockProduct f = π.blockProduct f * σ.blockProduct f := by
  have hprod : (M.glue hAB).blockProduct f =
      (∏ t ∈ π.parts \ M.S, f t) * (∏ t ∈ σ.parts \ M.T, f t) *
        (∏ t ∈ M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val), f t) := by
    rw [Finpartition.blockProduct, glue_parts, glueParts,
      Finset.prod_union (M.disjoint_unmatched_merged hAB),
      Finset.prod_union (M.disjoint_leftUnmatched_rightUnmatched hAB)]
  rw [hprod, Finset.prod_image (fun s1 hs1 s2 hs2 h => M.injOn_mergeMap hAB (Set.mem_univ s1)
    (Set.mem_univ s2) h)]
  simp_rw [hmul]
  rw [Finset.prod_mul_distrib]
  have hπ : π.blockProduct f = (∏ t ∈ π.parts \ M.S, f t) * (∏ s ∈ M.S.attach, f s.val) := by
    rw [Finpartition.blockProduct, ← Finset.prod_sdiff (M.hS), Finset.prod_attach M.S f]
  have hσ : σ.blockProduct f = (∏ t ∈ σ.parts \ M.T, f t) * (∏ s ∈ M.S.attach, f (M.e s).val) := by
    rw [Finpartition.blockProduct, ← Finset.prod_sdiff (M.hT)]
    congr 1
    rw [← Finset.prod_attach M.T f, Finset.attach_eq_univ, Finset.attach_eq_univ]
    exact (Equiv.prod_comp M.e (fun t : {x // x ∈ M.T} => f t.val)).symm
  rw [hπ, hσ]
  ac_rfl

end Matching

/-- The `T`-blocks that genuinely span the cut: they meet both `A` and `B`. -/
def mergedOf (T : Finpartition (A ∪ B)) : Finset (Finset α) :=
  T.parts.filter (fun D => (D ∩ A).Nonempty ∧ (D ∩ B).Nonempty)

lemma injOn_inter_left_mergedOf (T : Finpartition (A ∪ B)) :
    Set.InjOn (· ∩ A) (mergedOf T : Set (Finset α)) := by
  intro D1 hD1 D2 hD2 heq
  simp only [mergedOf, Finset.coe_filter, Set.mem_ofPred_eq] at hD1 hD2
  dsimp only at heq
  by_contra hne
  have hdisj : Disjoint (D1 ∩ A) (D2 ∩ A) :=
    (T.disjoint hD1.1 hD2.1 hne).mono inf_le_left inf_le_left
  exact (Finset.ne_empty_iff_nonempty.mpr hD2.2.1) (by simpa [heq, disjoint_self] using hdisj)

lemma injOn_inter_right_mergedOf (T : Finpartition (A ∪ B)) :
    Set.InjOn (· ∩ B) (mergedOf T : Set (Finset α)) := by
  intro D1 hD1 D2 hD2 heq
  simp only [mergedOf, Finset.coe_filter, Set.mem_ofPred_eq] at hD1 hD2
  dsimp only at heq
  by_contra hne
  have hdisj : Disjoint (D1 ∩ B) (D2 ∩ B) :=
    (T.disjoint hD1.1 hD2.1 hne).mono inf_le_left inf_le_left
  exact (Finset.ne_empty_iff_nonempty.mpr hD2.2.2) (by simpa [heq, disjoint_self] using hdisj)

/-- A map which is injective on a finite set gives a bijection onto its image. -/
lemma _root_.Set.InjOn.bijective_finset_image {γ δ : Type*} [DecidableEq δ] {s : Finset γ}
    {f : γ → δ}
    (hf : Set.InjOn f s) :
    Function.Bijective fun x : {x // x ∈ s} =>
      (⟨f x.val, Finset.mem_image_of_mem f x.property⟩ : {y // y ∈ s.image f}) :=
  ⟨fun x y h => Subtype.ext (hf x.property y.property (congrArg Subtype.val h)), fun y => by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

namespace Matching

variable {π : Finpartition A} {σ : Finpartition B}

/-- The partial matching extracted from a finpartition of `A ∪ B`: the merged blocks `D`, split into
their traces `D ∩ A` and `D ∩ B`. -/
noncomputable def ofFinpartition (T : Finpartition (A ∪ B)) :
    Matching (T.restrict (Finset.subset_union_left)) (T.restrict (Finset.subset_union_right)) where
  S := (mergedOf T).image (· ∩ A)
  T := (mergedOf T).image (· ∩ B)
  hS := Finset.image_subset_iff.2 fun _ hD => Finset.mem_erase.2
    ⟨(Finset.mem_filter.1 hD).2.1.ne_empty, Finset.mem_image_of_mem _ (Finset.mem_filter.1 hD).1⟩
  hT := Finset.image_subset_iff.2 fun _ hD => Finset.mem_erase.2
    ⟨(Finset.mem_filter.1 hD).2.2.ne_empty, Finset.mem_image_of_mem _ (Finset.mem_filter.1 hD).1⟩
  e := (Equiv.ofBijective _ (T.injOn_inter_left_mergedOf.bijective_finset_image)).symm.trans
    (Equiv.ofBijective _ (T.injOn_inter_right_mergedOf.bijective_finset_image))

/-- The matching extracted from `T` pairs the two traces of every merged block. -/
lemma ofFinpartition_e_apply (T : Finpartition (A ∪ B)) {D : Finset α} (hD : D ∈ mergedOf T)
    (h : D ∩ A ∈ (ofFinpartition T).S) : ((ofFinpartition T).e ⟨D ∩ A, h⟩).val = D ∩ B :=
  congrArg (fun x : {D // D ∈ mergedOf T} => x.val ∩ B)
    ((Equiv.ofBijective _ (T.injOn_inter_left_mergedOf.bijective_finset_image)).symm_apply_apply
      ⟨D, hD⟩)

-- A set contained in `A ∪ B` is the union of its two traces: `D = (D ∩ A) ∪ (D ∩ B)`.
private lemma union_inter_inter_eq_self {D A B : Finset α} (hD : D ⊆ A ∪ B) :
    (D ∩ A) ∪ (D ∩ B) = D := by
  rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hD]

-- A `T`-block that does not span the cut meets at most one of the two sides.
private lemma inter_eq_empty_of_not_merged (T : Finpartition (A ∪ B)) {D : Finset α}
    (hD : D ∈ T.parts) (hnot : D ∉ mergedOf T) : D ∩ A = ∅ ∨ D ∩ B = ∅ := by
  by_contra h
  exact hnot (by simpa [mergedOf, ← Finset.ne_empty_iff_nonempty] using ⟨hD, not_or.mp h⟩)

-- If `t` is a `T`-block that does not span the cut, no merged block has `t` as its trace:
-- any such block would share a point with `t` and hence equal `t` by `eq_of_mem_parts`.
private lemma not_mem_mergedOf_image_of_not_merged (T : Finpartition (A ∪ B)) {t : Finset α}
    (ht : t ∈ T.parts) (htm : t ∉ mergedOf T) (s : Finset α) :
    ¬ ∃ D ∈ mergedOf T, D ∩ s = t := by
  rintro ⟨D, hDm, hDt⟩
  obtain ⟨x, hx⟩ := T.nonempty_of_mem_parts ht
  exact htm ((T.eq_of_mem_parts (Finset.mem_filter.mp hDm).1 ht
    (Finset.mem_inter.mp (hDt ▸ hx)).1 hx) ▸ hDm)

-- Forward inclusion of `glue_ofFinpartition`: every block of the glued parts is a block of `T`.
private lemma glueParts_subset_parts (T : Finpartition (A ∪ B)) :
    (ofFinpartition T).glueParts ⊆ T.parts := by
  intro t ht
  -- Every `T`-block is the union of its `A`- and `B`-traces.
  have hsplit : ∀ ⦃D : Finset α⦄, D ∈ T.parts → (D ∩ A) ∪ (D ∩ B) = D :=
    fun D hD => union_inter_inter_eq_self (T.subset hD)
  -- Unfold `glueParts` (with both restricted partitions and the merged blocks) into three cases.
  simp only [glueParts, ofFinpartition, Finpartition.restrict,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, Finset.mem_attach,
    true_and] at ht
  rcases ht with (ht | ht) | ht
  · -- Unmatched left block `t = D ∩ A`: `D` is not merged, so it misses `B` and `D = t`.
    rcases ht with ⟨⟨htne, D, hD, rfl⟩, hnot⟩
    convert hD using 1
    rcases inter_eq_empty_of_not_merged T hD (fun hDm => hnot ⟨D, hDm, rfl⟩) with hDA | hDB
    · exact (htne hDA).elim
    · simpa [hDB] using hsplit hD
  · -- Unmatched right block `t = D ∩ B`, symmetric to the previous case.
    rcases ht with ⟨⟨htne, D, hD, rfl⟩, hnot⟩
    convert hD using 1
    rcases inter_eq_empty_of_not_merged T hD (fun hDm => hnot ⟨D, hDm, rfl⟩) with hDA | hDB
    · simpa [hDA] using hsplit hD
    · exact (htne hDB).elim
  · -- Merged block: `t` is the union of the two traces of a merged block `D`.
    obtain ⟨⟨_, hs⟩, rfl⟩ := ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hs
    have hDT : D ∈ T.parts := (Finset.mem_filter.1 hD).1
    exact ((congrArg ((D ∩ A) ∪ ·) (ofFinpartition_e_apply T hD hs)).trans (hsplit hDT)).symm ▸ hDT

-- Backward inclusion of `glue_ofFinpartition`: every block of `T` appears in the glued parts.
private lemma parts_subset_glueParts (T : Finpartition (A ∪ B)) :
    T.parts ⊆ (ofFinpartition T).glueParts := by
  intro t ht
  -- `t = (t ∩ A) ∪ (t ∩ B)`: `t` is a merged block iff it spans the cut, otherwise it is
  -- unmatched on exactly one side.
  have hsplit : (t ∩ A) ∪ (t ∩ B) = t := union_inter_inter_eq_self (T.subset ht)
  simp only [glueParts, ofFinpartition, Finpartition.restrict,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, Finset.mem_attach,
    true_and]
  by_cases htm : t ∈ mergedOf T
  · right
    -- `t` spans the cut: it is the merged block of the matched pair `⟨t ∩ A, t ∩ B⟩`.
    exact ⟨⟨t ∩ A, Finset.mem_image_of_mem (· ∩ A) htm⟩,
      (congrArg ((t ∩ A) ∪ ·) (ofFinpartition_e_apply T htm _)).trans hsplit⟩
  · by_cases hA : t ∩ A = ∅
    · left
      right
      -- `t` misses `A`, so it is the unmatched right block `t = t ∩ B`.
      refine ⟨?_, ?_⟩
      · refine ⟨T.ne_empty ht, t, ht, by simpa [hA] using hsplit⟩
      · exact not_mem_mergedOf_image_of_not_merged T ht htm B
    · left
      left
      -- `t` meets `A` but does not span the cut, so it misses `B`: unmatched left block.
      have htA : t ∩ A = t := by
        rcases inter_eq_empty_of_not_merged T ht htm with hA' | hB
        · exact (hA hA').elim
        · simpa [hB] using hsplit
      refine ⟨?_, ?_⟩
      · refine ⟨T.ne_empty ht, t, ht, htA⟩
      · exact not_mem_mergedOf_image_of_not_merged T ht htm A

/-- Gluing the matching extracted from `T` recovers `T`.

Informal proof.  Write `M := ofFinpartition T`, `π₀ := T.restrict subset_union_left`,
`σ₀ := T.restrict subset_union_right`.  We show `M.glueParts = T.parts` by double inclusion,
using the elementary fact that every `D ⊆ A ∪ B` satisfies `(D ∩ A) ∪ (D ∩ B) = D`, and that a
block `D ∈ T.parts` not in `mergedOf T` must satisfy `D ∩ A = ∅` or `D ∩ B = ∅` (it cannot meet
both sides), forcing `D ⊆ B` or `D ⊆ A` respectively via the first fact.

`(⊇)`: for `t ∈ T.parts`, either `t ∈ mergedOf T`, in which case `t = (t ∩ A) ∪ (t ∩ B)` is (by
construction of `ofFinpartition`) exactly the image of the matched pair `⟨t ∩ A, _⟩ : ↥M.S` under
`fun s => s.1 ∪ (M.e s).1`, see `ofFinpartition_e_apply`; or `t ∉ mergedOf T`, in which case `t` is
pure and lands in
`π₀.parts \ M.S` or `σ₀.parts \ M.T` (it is not in `M.S`/`M.T` since any block matched from that
side would, being nonempty and sharing a point with `t`, equal `t` by `Finpartition.eq_of_mem_parts`
and hence lie in `mergedOf T`, contradiction).

`(⊆)`: for `t ∈ π₀.parts \ M.S`, unfolding `restrict` gives `t = D ∩ A` for some `D ∈ T.parts`
with `t ≠ ∅`; since `t ∉ M.S` forces `D ∉ mergedOf T` (else `D ∩ A ∈ M.S`), purity gives
`D ∩ A = ∅` (impossible, `t ≠ ∅`) or `D ∩ B = ∅`, so `D = D ∩ A = t ∈ T.parts`.  Symmetrically for
`σ₀.parts \ M.T`.  For `t` in the merged-block image, `t = (D ∩ A) ∪ (D ∩ B)` for a merged block
`D`, so `t = D ∈ T.parts`. -/
lemma glue_ofFinpartition (T : Finpartition (A ∪ B)) (hAB : Disjoint A B) :
    (ofFinpartition T).glue hAB = T := by
  apply Finpartition.ext
  simp [glue_parts, Finset.Subset.antisymm (glueParts_subset_parts T)
    (parts_subset_glueParts T)]

/-- Matchings between the blocks of `π` and `σ` form a finite type: a matching is the same data as
a pair of subsets of `π.parts`, `σ.parts` together with a bijection between their coercions. -/
noncomputable instance instFintype : Fintype (Matching π σ) := by
  haveI : Fintype {S : Finset (Finset α) // S ⊆ π.parts} :=
    Fintype.subtype π.parts.powerset (fun S => Finset.mem_powerset)
  haveI : Fintype {T : Finset (Finset α) // T ⊆ σ.parts} :=
    Fintype.subtype σ.parts.powerset (fun T => Finset.mem_powerset)
  haveI : DecidableEq {S : Finset (Finset α) // S ⊆ π.parts} := Subtype.instDecidableEq
  haveI : DecidableEq {T : Finset (Finset α) // T ⊆ σ.parts} := Subtype.instDecidableEq
  exact Fintype.ofEquiv
    (Σ' (S' : {S : Finset (Finset α) // S ⊆ π.parts}) (T' : {T : Finset (Finset α) // T ⊆ σ.parts}),
      ({p // p ∈ S'.val} ≃ {q // q ∈ T'.val}))
    { toFun := fun x => ⟨x.1.val, x.2.1.val, x.1.property, x.2.1.property, x.2.2⟩
      invFun := fun M => ⟨⟨M.S, M.hS⟩, ⟨M.T, M.hT⟩, M.e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `M.glue hAB` restricted back to `A` recovers `π`. -/
lemma restrict_glue_left (M : Matching π σ) (hAB : Disjoint A B) :
    (M.glue hAB).restrict (Finset.subset_union_left) = π := by
  apply Finpartition.ext
  ext t
  rw [Finpartition.restrict, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨htne, D, hD, rfl⟩
    rw [glue_parts, glueParts, Finset.mem_union, Finset.mem_union] at hD
    rcases hD with (hD | hD) | hD
    · rw [Finset.inter_eq_left.mpr (π.subset (Finset.mem_sdiff.mp hD).1)]
      exact (Finset.mem_sdiff.mp hD).1
    · exfalso
      apply htne
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyD, hyA⟩
      exact (Finset.disjoint_left.mp hAB hyA) (σ.subset (Finset.mem_sdiff.mp hD).1 hyD)
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hD
      rw [union_inter_left_of_subset hAB (π.subset (M.hS s.property))
          (σ.subset (M.hT (M.e s).property))]
      exact M.hS s.property
  · intro ht
    by_cases hmatch : t ∈ M.S
    · refine ⟨Finset.ne_empty_iff_nonempty.mpr (π.nonempty_of_mem_parts ht),
        t ∪ (M.e ⟨t, hmatch⟩).val, ?_, ?_⟩
      · rw [glue_parts, glueParts]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨t, hmatch⟩, Finset.mem_attach _ _, rfl⟩)
      · exact union_inter_left_of_subset hAB (π.subset ht)
          (σ.subset (M.hT (M.e ⟨t, hmatch⟩).property))
    · refine ⟨Finset.ne_empty_iff_nonempty.mpr (π.nonempty_of_mem_parts ht), t, ?_, ?_⟩
      · rw [glue_parts, glueParts]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, hmatch⟩))
      · exact Finset.inter_eq_left.mpr (π.subset ht)

/-- `M.glue hAB` restricted back to `B` recovers `σ`. -/
lemma restrict_glue_right (M : Matching π σ) (hAB : Disjoint A B) :
    (M.glue hAB).restrict (Finset.subset_union_right) = σ := by
  apply Finpartition.ext
  ext t
  rw [Finpartition.restrict, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨htne, D, hD, rfl⟩
    rw [glue_parts, glueParts, Finset.mem_union, Finset.mem_union] at hD
    rcases hD with (hD | hD) | hD
    · exfalso
      apply htne
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyD, hyB⟩
      exact (Finset.disjoint_left.mp hAB (π.subset (Finset.mem_sdiff.mp hD).1 hyD)) hyB
    · rw [Finset.inter_eq_left.mpr (σ.subset (Finset.mem_sdiff.mp hD).1)]
      exact (Finset.mem_sdiff.mp hD).1
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hD
      rw [union_inter_right_of_subset hAB (π.subset (M.hS s.property))
          (σ.subset (M.hT (M.e s).property))]
      exact M.hT (M.e s).property
  · intro ht
    by_cases hmatch : t ∈ M.T
    · refine ⟨Finset.ne_empty_iff_nonempty.mpr (σ.nonempty_of_mem_parts ht),
        (M.e.symm ⟨t, hmatch⟩).val ∪ t, ?_, ?_⟩
      · rw [glue_parts, glueParts]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨M.e.symm ⟨t, hmatch⟩, Finset.mem_attach _ _, by rw [Equiv.apply_symm_apply]⟩)
      · rw [union_inter_right_of_subset hAB (π.subset (M.hS (M.e.symm ⟨t, hmatch⟩).property))
          (σ.subset ht)]
    · refine ⟨Finset.ne_empty_iff_nonempty.mpr (σ.nonempty_of_mem_parts ht), t, ?_, ?_⟩
      · rw [glue_parts, glueParts]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, hmatch⟩))
      · exact Finset.inter_eq_left.mpr (σ.subset ht)

/-- In the glue of a matching, the blocks meeting both sides of the cut are exactly the merged
blocks. -/
lemma mergedOf_glue (M : Matching π σ) (hAB : Disjoint A B) :
    mergedOf (M.glue hAB) =
      M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val) := by
  ext t
  rw [mergedOf, glue_parts]
  constructor
  · intro ht
    rw [Finset.mem_filter, glueParts, Finset.mem_union, Finset.mem_union] at ht
    rcases ht with ⟨(ht | ht) | ht, hspan⟩
    · exact False.elim (hspan.2.elim fun x hx =>
        (Finset.disjoint_left.mp hAB)
          (π.subset (Finset.mem_sdiff.mp ht).1 (Finset.mem_inter.mp hx).1)
          (Finset.mem_inter.mp hx).2)
    · exact False.elim (hspan.1.elim fun x hx =>
        (Finset.disjoint_left.mp hAB)
          (Finset.mem_inter.mp hx).2
          (σ.subset (Finset.mem_sdiff.mp ht).1 (Finset.mem_inter.mp hx).1))
    · exact ht
  · intro ht
    rw [Finset.mem_filter, glueParts]
    exact ⟨Finset.mem_union_right _ ht, M.merged_inter_nonempty hAB ht⟩

-- Intersecting a merged block of `M` with `A` recovers its `π`-side: if a merged block has
-- `A`-trace `p`, then `p` is a matched `π`-block of `M`.
private lemma mem_left_of_merged_inter (M : Matching π σ) (hAB : Disjoint A B)
    {p t : Finset α} (ht : t ∈ M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val))
    (htp : t ∩ A = p) : p ∈ M.S := by
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp ht
  -- The trace of the merged block `s.1 ∪ (M.e s).1` on `A` is exactly `s.1`, so `p = s.1`.
  have hleft := union_inter_left_of_subset hAB (π.subset (M.hS s.property))
      (σ.subset (M.hT (M.e s).property))
  have hp_eq := (htp.symm.trans (congrArg (· ∩ A) hs).symm).trans hleft
  exact hp_eq ▸ s.property

-- Intersecting a merged block of `M` with `B` recovers its `σ`-side: if a merged block has
-- `B`-trace `q`, then `q` is a matched `σ`-block of `M`.
private lemma mem_right_of_merged_inter (M : Matching π σ) (hAB : Disjoint A B)
    {q t : Finset α} (ht : t ∈ M.S.attach.image (fun s => (s.val : Finset α) ∪ (M.e s).val))
    (htq : t ∩ B = q) : q ∈ M.T := by
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp ht
  -- The trace of the merged block `s.1 ∪ (M.e s).1` on `B` is exactly `(M.e s).1`, so `q` is
  -- the matched `σ`-block.
  have hright := union_inter_right_of_subset hAB (π.subset (M.hS s.property))
      (σ.subset (M.hT (M.e s).property))
  have hq_eq := (htq.symm.trans (congrArg (· ∩ B) hs).symm).trans hright
  exact hq_eq ▸ (M.e s).property

-- If two matchings glue to the same partition, their matched `π`-blocks agree: every merged
-- block of `M₁` occurs among the merged blocks of `M₂`, and its `A`-trace pins down the
-- `π`-side.
private lemma S_eq_of_glue_eq (M₁ M₂ : Matching π σ) (hAB : Disjoint A B)
    (hglue : M₁.glue hAB = M₂.glue hAB) : M₁.S = M₂.S := by
  ext p
  constructor
  · intro hp
    -- The merged block of `M₁` containing `p` lies in the common merged-block set of `M₂`.
    exact mem_left_of_merged_inter M₂ hAB
      (by
        rw [← M₂.mergedOf_glue hAB, ← hglue, M₁.mergedOf_glue hAB]
        exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
      (union_inter_left_of_subset hAB (π.subset (M₁.hS hp))
        (σ.subset (M₁.hT (M₁.e ⟨p, hp⟩).property)))
  · intro hp
    -- Symmetric: transfer `p`'s merged block of `M₂` back to `M₁` using `hglue.symm`.
    exact mem_left_of_merged_inter M₁ hAB
      (by
        rw [← M₁.mergedOf_glue hAB, ← hglue.symm, M₂.mergedOf_glue hAB]
        exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
      (union_inter_left_of_subset hAB (π.subset (M₂.hS hp))
        (σ.subset (M₂.hT (M₂.e ⟨p, hp⟩).property)))

-- If two matchings glue to the same partition, their matched `σ`-blocks agree, by the
-- symmetric argument on the `B`-side of the cut.
private lemma T_eq_of_glue_eq (M₁ M₂ : Matching π σ) (hAB : Disjoint A B)
    (hglue : M₁.glue hAB = M₂.glue hAB) : M₁.T = M₂.T := by
  ext q
  constructor
  · intro hq
    -- The merged block of `M₁` whose `σ`-side is `q` lies in the common merged-block set.
    let s₁ := M₁.e.symm ⟨q, hq⟩
    exact mem_right_of_merged_inter M₂ hAB
      (by
        rw [← M₂.mergedOf_glue hAB, ← hglue, M₁.mergedOf_glue hAB]
        exact Finset.mem_image.mpr ⟨s₁, Finset.mem_attach _ _, by simp [s₁]⟩)
      (union_inter_right_of_subset hAB (π.subset (M₁.hS s₁.property)) (σ.subset (M₁.hT hq)))
  · intro hq
    -- Symmetric: transfer `q`'s merged block of `M₂` back to `M₁` using `hglue.symm`.
    let s₂ := M₂.e.symm ⟨q, hq⟩
    exact mem_right_of_merged_inter M₁ hAB
      (by
        rw [← M₁.mergedOf_glue hAB, ← hglue.symm, M₂.mergedOf_glue hAB]
        exact Finset.mem_image.mpr ⟨s₂, Finset.mem_attach _ _, by simp [s₂]⟩)
      (union_inter_right_of_subset hAB (π.subset (M₂.hS s₂.property)) (σ.subset (M₂.hT hq)))

-- If two matchings glue to the same partition, they are equal: the two previous lemmas give
-- `S`- and `T`-equality, and intersecting a common merged block with `A` (resp. `B`) pins down
-- the matched pair `s ↦ (s.1, (e s).1)`, so `e₁ = e₂` by `Equiv.ext`.
private lemma eq_of_glue_eq (M₁ M₂ : Matching π σ) (hAB : Disjoint A B)
    (hglue : M₁.glue hAB = M₂.glue hAB) : M₁ = M₂ := by
  have hS := S_eq_of_glue_eq M₁ M₂ hAB hglue
  have hT := T_eq_of_glue_eq M₁ M₂ hAB hglue
  rcases M₁ with ⟨S₁, T₁, hS₁, hT₁, e₁⟩
  rcases M₂ with ⟨S₂, T₂, hS₂, hT₂, e₂⟩
  cases hS
  cases hT
  congr
  ext s
  let M₁' : Matching π σ := { S := S₁, T := T₁, hS := hS₁, hT := hT₁, e := e₁ }
  let M₂' : Matching π σ := { S := S₁, T := T₁, hS := hS₂, hT := hT₂, e := e₂ }
  have hmerged : s.val ∪ (e₁ s).val ∈
      S₁.attach.image (fun s => (s.val : Finset α) ∪ (e₂ s).val) := by
    rw [← M₂'.mergedOf_glue hAB, ← hglue, M₁'.mergedOf_glue hAB]
    exact Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩
  obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp hmerged
  have hleft₁ := union_inter_left_of_subset hAB (π.subset (hS₁ s.property))
      (σ.subset (hT₁ (e₁ s).property))
  have hleft₂ := union_inter_left_of_subset hAB (π.subset (hS₂ s'.property))
      (σ.subset (hT₂ (e₂ s').property))
  have hs_eq := Subtype.ext ((hleft₁.symm.trans (congrArg (· ∩ A) hs').symm).trans hleft₂)
  subst s'
  have hright₁ := union_inter_right_of_subset hAB (π.subset (hS₁ s.property))
      (σ.subset (hT₁ (e₁ s).property))
  have hright₂ := union_inter_right_of_subset hAB (π.subset (hS₂ s.property))
      (σ.subset (hT₂ (e₂ s).property))
  have heq_fin := (hright₁.symm.trans (congrArg (· ∩ B) hs').symm).trans hright₂
  rw [heq_fin]

/-- Distinct matchings glue to distinct partitions of `A ∪ B`.

Informal proof.  Suppose `M.glue hAB = M'.glue hAB =: T`.  A block of `T` meets both `A` and `B`
exactly when it is a merged block, i.e. `mergedOf T = M.S.attach.image (fun s => s.1 ∪ (M.e s).1)
= M'.S.attach.image (fun s => s.1 ∪ (M'.e s).1)` (unmatched blocks lie entirely on one side by
`merged_inter_nonempty`/disjointness, exactly as in `glue_ofFinpartition`).  Intersecting this
common set of blocks with `A` (respectively `B`) and using `union_inter_left_of_subset`/
`union_inter_right_of_subset` identifies it with `M.S` and with `M'.S` (respectively `M.T`,
`M'.T`), so `M.S = M'.S` and `M.T = M'.T`.  Finally, for `s : ↥M.S`, the block `s.1 ∪ (M.e s).1`
lies in the common merged-block set, hence equals `s'.1 ∪ (M'.e s').1` for some `s' : ↥M'.S = ↥M.S`;
intersecting with `A` forces `s' = s`, and intersecting with `B` then forces
`(M.e s).1 = (M'.e s).1`; so `M.e = M'.e` by `Equiv.ext`, giving `M = M'`. -/
lemma glue_injective (hAB : Disjoint A B) :
    Function.Injective (fun M : Matching π σ => M.glue hAB) :=
  fun M₁ M₂ hglue => eq_of_glue_eq M₁ M₂ hAB hglue

/-- Two finite sets with `m` elements have `m!` bijections. -/
private lemma card_equiv_between_finsets_of_card_eq {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (S : Finset γ) (T : Finset δ)
    {m : ℕ} (hS : S.card = m) (hT : T.card = m) :
    Fintype.card ({x // x ∈ S} ≃ {y // y ∈ T}) = m.factorial := by
  rw [Fintype.card_equiv (Fintype.card_eq.mp (by simp [hS, hT])).some,
    Fintype.card_coe, hS]

/-- A matching of `m` pairs of blocks is the same data as `m`-element sets `S ⊆ π.parts` and
`T ⊆ σ.parts` together with a bijection between them. -/
private noncomputable def matchingCardEquiv (m : ℕ) :
    {M : Matching π σ // M.S.card = m} ≃
      Σ (S' : {S : Finset (Finset α) // S ∈ π.parts.powersetCard m})
        (T' : {T : Finset (Finset α) // T ∈ σ.parts.powersetCard m}),
        ({p // p ∈ S'.val} ≃ {q // q ∈ T'.val}) where
  toFun M := ⟨⟨M.val.S, Finset.mem_powersetCard.2 ⟨M.val.hS, M.property⟩⟩,
    ⟨M.val.T, Finset.mem_powersetCard.2 ⟨M.val.hT, M.val.card_T_eq_card_S.trans M.property⟩⟩,
    M.val.e⟩
  invFun x := ⟨⟨x.1.val, x.2.1.val, (Finset.mem_powersetCard.1 x.1.property).1,
    (Finset.mem_powersetCard.1 x.2.1.property).1, x.2.2⟩,
    (Finset.mem_powersetCard.1 x.1.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of matchings of `m` pairs of blocks of `π` and `σ` is `p.choose m * q.choose m * m!`,
where `p` and `q` are the numbers of blocks of `π` and `σ`. -/
lemma card_filter_card_S_eq (m : ℕ) :
    (Finset.univ.filter (fun M : Matching π σ => M.S.card = m)).card =
      π.parts.card.choose m * σ.parts.card.choose m * m.factorial := by
  have hfiber (S' : {S : Finset (Finset α) // S ∈ π.parts.powersetCard m})
      (T' : {T : Finset (Finset α) // T ∈ σ.parts.powersetCard m}) :
      Fintype.card ({p // p ∈ S'.val} ≃ {q // q ∈ T'.val}) = m.factorial :=
    card_equiv_between_finsets_of_card_eq S'.val T'.val
      (Finset.mem_powersetCard.mp S'.property).2 (Finset.mem_powersetCard.mp T'.property).2
  rw [← Fintype.card_subtype (fun M : Matching π σ => M.S.card = m),
    Fintype.card_congr (matchingCardEquiv m)]
  simp [hfiber, Nat.mul_assoc]

/-- A matching has at most as many pairs as the smaller number of available blocks. -/
lemma card_S_le_min (M : Matching π σ) : M.S.card ≤ Nat.min π.parts.card σ.parts.card :=
  le_min (Finset.card_le_card M.hS) (M.card_T_eq_card_S ▸ Finset.card_le_card M.hT)

/-- Sum a coefficient depending only on the number of pairs of a matching by first choosing this
number: `card_filter_card_S_eq` counts the matchings with `m` pairs, and `card_S_le_min` bounds
`m`. -/
lemma sum_coeff_card_S {R : Type*} [CommRing R] (c : ℕ → R) :
    (∑ M : Matching π σ, c M.S.card) =
      ∑ m ∈ Finset.range (Nat.min π.parts.card σ.parts.card + 1),
        (((π.parts.card.choose m) * (σ.parts.card.choose m) * m.factorial : ℕ) : R) * c m := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun M : Matching π σ => M.S.card)
    (fun M _ => Finset.mem_range.2 (Nat.lt_succ_of_le M.card_S_le_min))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl fun M hM => congrArg c (Finset.mem_filter.1 hM).2, Finset.sum_const,
    card_filter_card_S_eq, nsmul_eq_mul]

end Matching

-- Turn a fiber element into a matching: extract the merged blocks via `Matching.ofFinpartition`
-- and transport the type along the two trace equalities `hπ`, `hσ`.
private noncomputable def traceFiberToMatching (π : Finpartition A) (σ : Finpartition B)
    (T : Finpartition (A ∪ B))
    (hπ : T.restrict (Finset.subset_union_left) = π)
    (hσ : T.restrict (Finset.subset_union_right) = σ) : Matching π σ := by
  cases hπ
  cases hσ
  exact Matching.ofFinpartition T

-- Round-trip 1: gluing the matching extracted from `T` recovers `T` (`Matching.glue_ofFinpartition`
-- applied after the transport along the trace equalities collapses to `rfl`).
private lemma glue_traceFiberToMatching (π : Finpartition A) (σ : Finpartition B)
    (hAB : Disjoint A B) (T : Finpartition (A ∪ B))
    (hπ : T.restrict (Finset.subset_union_left) = π)
    (hσ : T.restrict (Finset.subset_union_right) = σ) :
    (traceFiberToMatching π σ T hπ hσ).glue hAB = T := by
  cases hπ
  cases hσ
  exact Matching.glue_ofFinpartition T hAB

-- Round-trip 2: extracting from the glue of `M` recovers `M`.  We use injectivity of `glue`
-- (`Matching.glue_injective`) together with round-trip 1 applied to `M.glue hAB`.
private lemma traceFiberToMatching_glue (π : Finpartition A) (σ : Finpartition B)
    (hAB : Disjoint A B) (M : Matching π σ) :
    traceFiberToMatching π σ (M.glue hAB) (Matching.restrict_glue_left M hAB)
        (Matching.restrict_glue_right M hAB) = M :=
  Matching.glue_injective hAB
    (glue_traceFiberToMatching π σ hAB (M.glue hAB) (Matching.restrict_glue_left M hAB)
      (Matching.restrict_glue_right M hAB))

-- The extracted matching is independent of which proofs of the two trace equalities are supplied
-- (both are propositions, so the transported data is the same).  This makes the fiber reindexing
-- well-defined even when the membership proof of the fiber is constructed in two different ways.
private lemma traceFiberToMatching_congr (π : Finpartition A) (σ : Finpartition B)
    (T : Finpartition (A ∪ B))
    (hπ : T.restrict (Finset.subset_union_left) = π)
    (hπ' : T.restrict (Finset.subset_union_left) = π)
    (hσ : T.restrict (Finset.subset_union_right) = σ)
    (hσ' : T.restrict (Finset.subset_union_right) = σ) :
    traceFiberToMatching π σ T hπ hσ = traceFiberToMatching π σ T hπ' hσ' := by
  cases hπ; cases hσ; cases hπ'; cases hσ'
  rfl

-- The cumulant summand of a glued partition `M.glue hAB` factors into the two trace block
-- products and a coefficient depending only on `M.S.card`: the block product splits across the cut
-- (`hsplit` applied to each matched pair), and `Matching.card_glueParts` identifies the number of
-- blocks of the glued partition as `p + q - |M|`.
private lemma glue_summand_eq {R : Type*} [CommRing R] (hAB : Disjoint A B)
    (f : Finset α → R) (hsplit : ∀ D : Finset α, f D = f (D ∩ A) * f (D ∩ B))
    (π : Finpartition A) (σ : Finpartition B) (M : Matching π σ) :
    cumulantCoefficient (M.glue hAB) * (M.glue hAB).blockProduct f =
      (π.blockProduct f * σ.blockProduct f) *
        ((-1 : R) ^ (π.parts.card + σ.parts.card - M.S.card - 1) *
          ((π.parts.card + σ.parts.card - M.S.card - 1).factorial : R)) := by
  have hcoeff : cumulantCoefficient (M.glue hAB) =
      (-1 : R) ^ (π.parts.card + σ.parts.card - M.S.card - 1) *
        ((π.parts.card + σ.parts.card - M.S.card - 1).factorial : R) := by
    simp [cumulantCoefficient, Matching.card_glueParts M hAB]
  have hblock : (M.glue hAB).blockProduct f = π.blockProduct f * σ.blockProduct f :=
    Matching.blockProduct_glue M hAB f (fun s => by
      -- per matched pair, `hsplit` turns the union into the product of the two traces
      rw [hsplit ((s.val : Finset α) ∪ (M.e s).val),
        union_inter_left_of_subset hAB (π.subset (M.hS s.property))
            (σ.subset (M.hT (M.e s).property)),
        union_inter_right_of_subset hAB (π.subset (M.hS s.property))
            (σ.subset (M.hT (M.e s).property))])
  rw [hblock, hcoeff, mul_comm]

-- Regroup the defining sum over all partitions of `A ∪ B` by the trace pair: first by the
-- `A`-trace, then by the `B`-trace inside each `A`-class (`Finset.sum_fiberwise` on the product
-- type `Finpartition A × Finpartition B`).
private lemma sum_cumulant_by_trace {R : Type*} [CommRing R] (f : Finset α → R) :
    (∑ T : Finpartition (A ∪ B), cumulantCoefficient T * T.blockProduct f) =
      ∑ π : Finpartition A, ∑ σ : Finpartition B,
        ∑ T ∈ Finset.univ.filter (fun T : Finpartition (A ∪ B) =>
            T.restrict (Finset.subset_union_left) = π ∧ T.restrict (Finset.subset_union_right) = σ),
          cumulantCoefficient T * T.blockProduct f := by
  calc
    (∑ T : Finpartition (A ∪ B), cumulantCoefficient T * T.blockProduct f)
        = ∑ π : Finpartition A, ∑ σ : Finpartition B,
            ∑ T ∈ Finset.univ.filter (fun T : Finpartition (A ∪ B) =>
                (T.restrict (Finset.subset_union_left),
                 T.restrict (Finset.subset_union_right)) = (π, σ)),
              cumulantCoefficient T * T.blockProduct f := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finpartition (A ∪ B)))
        (fun T => (T.restrict (Finset.subset_union_left), T.restrict (Finset.subset_union_right)))
        (fun T => cumulantCoefficient T * T.blockProduct f),
        Fintype.sum_prod_type]
    _ = ∑ π : Finpartition A, ∑ σ : Finpartition B,
          ∑ T ∈ Finset.univ.filter (fun T : Finpartition (A ∪ B) =>
              T.restrict (Finset.subset_union_left) = π ∧
              T.restrict (Finset.subset_union_right) = σ),
            cumulantCoefficient T * T.blockProduct f :=
      Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl (fun σ _ =>
        Finset.sum_congr (by ext T; simp [Prod.ext_iff]) (fun _ _ => rfl)))

-- Within a fixed trace pair fiber, the sum over partitions reindexes along the bijection
-- `M ↦ M.glue hAB` (`traceFiberToMatching` is the inverse, see the two round-trip lemmas above).
private lemma sum_traceFiber_eq_sum_matching {R : Type*} [CommRing R] (hAB : Disjoint A B)
    (f : Finset α → R) (π : Finpartition A) (σ : Finpartition B) :
    (∑ T ∈ Finset.univ.filter (fun T : Finpartition (A ∪ B) =>
        T.restrict (Finset.subset_union_left) = π ∧ T.restrict (Finset.subset_union_right) = σ),
      cumulantCoefficient T * T.blockProduct f) =
      ∑ M : Matching π σ, cumulantCoefficient (M.glue hAB) * (M.glue hAB).blockProduct f := by
  -- `Finset.sum_bij` with `T ↦ traceFiberToMatching π σ T ...`; injectivity and surjectivity
  -- are the two round-trip lemmas, and the summand equality is round-trip 1 applied to `T`.
  apply Finset.sum_bij (fun T hT =>
      traceFiberToMatching π σ T (Finset.mem_filter.mp hT).2.1 (Finset.mem_filter.mp hT).2.2)
  · intro T _
    exact Finset.mem_univ _
  · intro T₁ hT₁ T₂ hT₂ h
    -- injectivity: two matchings that glue to the same partition are equal
    simpa [glue_traceFiberToMatching π σ hAB T₁ (Finset.mem_filter.mp hT₁).2.1
        (Finset.mem_filter.mp hT₁).2.2,
      glue_traceFiberToMatching π σ hAB T₂ (Finset.mem_filter.mp hT₂).2.1
        (Finset.mem_filter.mp hT₂).2.2] using
        congrArg (fun M : Matching π σ => M.glue hAB) h
  · intro M _
    -- surjectivity: `M` is extracted from its own glue
    have hmem : M.glue hAB ∈ Finset.univ.filter (fun T : Finpartition (A ∪ B) =>
        T.restrict (Finset.subset_union_left) = π ∧ T.restrict (Finset.subset_union_right) = σ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨Matching.restrict_glue_left M hAB, Matching.restrict_glue_right M hAB⟩⟩
    -- the extracted matching differs from `M` only by the choice of the trace-equality proofs
    exact ⟨M.glue hAB, hmem,
      (traceFiberToMatching_congr π σ (M.glue hAB) (Finset.mem_filter.mp hmem).2.1
        (Matching.restrict_glue_left M hAB) (Finset.mem_filter.mp hmem).2.2
        (Matching.restrict_glue_right M hAB)).trans (traceFiberToMatching_glue π σ hAB M)⟩
  · intro T hT
    -- the summand of `T` is the glued summand of the matching extracted from `T`
    rw [glue_traceFiberToMatching π σ hAB T (Finset.mem_filter.mp hT).2.1
      (Finset.mem_filter.mp hT).2.2]

/-- The cumulant transform on `A ∪ B` of a function that factors across the cut `A | B`, as a sum
over the traces of the partitions on `A` and `B` and over the matchings between the blocks of the
traces.

Informal proof. Expand `cumulantTransform` using `hne`. Regroup a partition `T` of `A ∪ B` by
its two restrictions to `A` and `B`. For fixed traces `π` and `σ`, the fiber is in bijection with
`Matching π σ` via `M ↦ M.glue hAB`; injectivity is `Matching.glue_injective` and surjectivity is
`Matching.ofFinpartition` plus `Matching.glue_ofFinpartition` (`traceFiberToMatching` with the two
round-trip lemmas `glue_traceFiberToMatching`/`traceFiberToMatching_glue`). On a glued partition,
`Matching.blockProduct_glue` turns the block product into `π.blockProduct f * σ.blockProduct f`,
with `hsplit` applied to each matched union using `union_inter_left_of_subset` and
`union_inter_right_of_subset`; `Matching.card_glueParts` changes the cumulant coefficient to the
coefficient depending on `M.S.card` displayed below. The matchings are counted in
`cumulantTransform_eq_sum_matching`. -/
lemma cumulantTransform_eq_sum_matchings_by_trace {R : Type*} [CommRing R]
    (hAB : Disjoint A B) (hne : A ∪ B ≠ ∅) (f : Finset α → R)
    (hsplit : ∀ D : Finset α, f D = f (D ∩ A) * f (D ∩ B)) :
    cumulantTransform f (A ∪ B) =
      ∑ π : Finpartition A, ∑ σ : Finpartition B, (π.blockProduct f * σ.blockProduct f) *
        (∑ M : Matching π σ,
          ((-1 : R) ^ (π.parts.card + σ.parts.card - M.S.card - 1) *
            ((π.parts.card + σ.parts.card - M.S.card - 1).factorial : R))) := by
  calc
    cumulantTransform f (A ∪ B) =
        ∑ T : Finpartition (A ∪ B), cumulantCoefficient T * T.blockProduct f := by
      -- `A ∪ B ≠ ∅`, so `cumulantTransform` uses its nonempty (sum) branch
      simp [cumulantTransform, hne]
    _ = ∑ π : Finpartition A, ∑ σ : Finpartition B,
          ∑ T ∈ Finset.univ.filter (fun T : Finpartition (A ∪ B) =>
              T.restrict (Finset.subset_union_left) = π ∧
              T.restrict (Finset.subset_union_right) = σ),
            cumulantCoefficient T * T.blockProduct f :=
      sum_cumulant_by_trace f
    _ = ∑ π : Finpartition A, ∑ σ : Finpartition B,
          ∑ M : Matching π σ, cumulantCoefficient (M.glue hAB) * (M.glue hAB).blockProduct f :=
      Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl (fun σ _ =>
        sum_traceFiber_eq_sum_matching hAB f π σ))
    _ = ∑ π : Finpartition A, ∑ σ : Finpartition B, (π.blockProduct f * σ.blockProduct f) *
          (∑ M : Matching π σ,
            ((-1 : R) ^ (π.parts.card + σ.parts.card - M.S.card - 1) *
              ((π.parts.card + σ.parts.card - M.S.card - 1).factorial : R))) :=
      Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl (fun σ _ =>
        (Finset.sum_congr rfl (fun M _ => glue_summand_eq hAB f hsplit π σ M)).trans (by
          simp [Finset.mul_sum])))

/-- The cumulant transform on `A ∪ B` of a function that factors across the cut `A | B`, as a double
sum over the partitions `π` of `A` and `σ` of `B`. The coefficient of `(π, σ)` is the sum of
`cumulantTransform_eq_sum_matchings_by_trace` over the matchings, grouped by their number `m` of
pairs with `Matching.sum_coeff_card_S`. -/
lemma cumulantTransform_eq_sum_matching {R : Type*} [CommRing R] (hAB : Disjoint A B)
    (hne : A ∪ B ≠ ∅) (f : Finset α → R) (hsplit : ∀ D : Finset α, f D = f (D ∩ A) * f (D ∩ B)) :
    cumulantTransform f (A ∪ B) =
      ∑ π : Finpartition A, ∑ σ : Finpartition B, (π.blockProduct f * σ.blockProduct f) *
        (∑ m ∈ Finset.range (Nat.min π.parts.card σ.parts.card + 1),
          ((((π.parts.card.choose m) * (σ.parts.card.choose m) * m.factorial : ℕ) : R) *
            ((-1 : R) ^ (π.parts.card + σ.parts.card - m - 1) *
              ((π.parts.card + σ.parts.card - m - 1).factorial : R)))) := by
  rw [cumulantTransform_eq_sum_matchings_by_trace hAB hne f hsplit]
  exact Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl (fun σ _ => by
    rw [Matching.sum_coeff_card_S
      (π := π) (σ := σ)
      (c := fun m : ℕ =>
        ((-1 : R) ^ (π.parts.card + σ.parts.card - m - 1) *
          ((π.parts.card + σ.parts.card - m - 1).factorial : R)))]))

end TracePairMatching

end Finpartition

end
