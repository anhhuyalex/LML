/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransform
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TauCeti.Order.Partition.Pairing

/-!
# Pairings of a finite set

A pairing of a finite set is a finite partition into blocks with two elements. This file proves the
recursion that removes one element together with its partner, which gives Wick's formula later.

## Main definitions

* `Finpartition.Pairing`: a finite partition whose blocks all have cardinality two.
* `Finpartition.pairingSum`: sum of block products over pairings.
* `Finpartition.Pairing.partner`: the other element of the block of a given element.

## Main results

* `Finpartition.Pairing.eraseEquiv`: pairings of `s` correspond to a partner `b` of a fixed element
  `a` and a pairing of the rest.
* `Finpartition.pairingSum_erase`: the recursion for `pairingSum`.
* `Finpartition.cumulantTransform_of_card_eq_four`: the fourth cumulant of a weight that vanishes on
  the singletons.

`Finpartition.IsPairing` is the predicate of Tau Ceti.
-/

@[expose] public section

open scoped BigOperators

namespace Finpartition

variable {α β R : Type*} [DecidableEq α]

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
theorem pairingSum_erase {R : Type*} [CommSemiring R] (f : Finset α → R)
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

/-! ### Weights that vanish on small or on odd blocks -/

/-- A partition of a set of odd cardinality has a block of odd cardinality. -/
theorem exists_odd_block_of_odd_card {s : Finset α} (P : Finpartition s) (hs : Odd s.card) :
    ∃ B ∈ P.parts, Odd B.card := by
  by_contra! h
  refine Nat.not_even_iff_odd.2 hs ?_
  rw [← P.sum_card_parts, even_iff_two_dvd]
  exact Finset.dvd_sum fun B hB => (h B hB).two_dvd

/-- The cumulant transform of a weight that vanishes on the blocks of odd cardinality vanishes on
the sets of odd cardinality, because every partition of such a set has a block of odd
cardinality. -/
theorem cumulantTransform_eq_zero_of_odd [CommRing R] {f : Finset α → R}
    (hodd : ∀ B : Finset α, Odd B.card → f B = 0) {s : Finset α} (hs : Odd s.card) :
    cumulantTransform f s = 0 := by
  rw [cumulantTransform]
  split_ifs with h
  · rfl
  refine Finset.sum_eq_zero fun P _ => ?_
  obtain ⟨B, hB, hBodd⟩ := P.exists_odd_block_of_odd_card hs
  rw [blockProduct_def, Finset.prod_eq_zero hB (hodd B hBodd), mul_zero]

/-- **The fourth cumulant of a weight that vanishes on the singletons.** On a set with four
elements, the cumulant transform is the weight of the set minus the sum over the three pairings.
Every other partition has a block with one element. -/
theorem cumulantTransform_of_card_eq_four [CommRing R] {f : Finset α → R}
    (hsingle : ∀ i, f {i} = 0) {s : Finset α} (hs : s.card = 4) :
    cumulantTransform f s = f s - pairingSum f s := by
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hterm (P : Finpartition s) : cumulantCoefficient P * P.blockProduct f =
      (if P = ⊤ then P.blockProduct f else 0) -
        if ∀ B ∈ P.parts, B.card = 2 then P.blockProduct f else 0 := by
    by_cases h1 : ∃ B ∈ P.parts, B.card = 1
    · obtain ⟨B, hB, hcard⟩ := h1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard
      have h0 : P.blockProduct f = 0 := Finset.prod_eq_zero hB (hsingle i)
      simp [h0]
    -- all blocks have at least two elements, so there are at most two of them
    push Not at h1
    have htwo (B) (hB : B ∈ P.parts) : 2 ≤ B.card := by
      have := (P.nonempty_of_mem_parts hB).card_pos
      have := h1 B hB
      omega
    have hsum : ∑ B ∈ P.parts, B.card = 4 := P.sum_card_parts.trans hs
    have hle := P.parts.card_nsmul_le_sum _ 2 htwo
    rw [hsum, smul_eq_mul] at hle
    have hpos : 0 < P.parts.card := Finset.card_pos.2 (P.parts_nonempty hne.ne_empty)
    have htop : P = ⊤ ↔ P.parts.card = 1 := (P.card_parts_eq_one_iff hne.ne_empty).symm
    have hpair : (∀ B ∈ P.parts, B.card = 2) ↔ P.parts.card = 2 := by
      refine ⟨fun h => ?_, fun h B hB => ?_⟩
      · rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul] at hsum
        omega
      · have : _ ≤ ∑ C ∈ P.parts.erase B, C.card := (P.parts.erase B).card_nsmul_le_sum _ 2
          fun C hC => htwo C (Finset.mem_of_mem_erase hC)
        rw [Finset.card_erase_of_mem hB, h, smul_eq_mul] at this
        have := Finset.add_sum_erase _ (fun C => C.card) hB
        have := htwo B hB
        omega
    simp only [htop, hpair, cumulantCoefficient_def]
    obtain h | h : P.parts.card = 1 ∨ P.parts.card = 2 := by omega
    all_goals simp [h]
  rw [cumulantTransform, ite_eq_right hne.ne_empty, Finset.sum_congr rfl fun P _ => hterm P]
  simp [blockProduct_top hne, pairingSum_eq_sum_filter, Finset.sum_filter]

end Finpartition

end
