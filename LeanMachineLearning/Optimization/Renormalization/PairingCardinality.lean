/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.FinpartitionPairing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Counting pair partitions of finite sets

The weighted pairing recursion gives the count for any finite set of even cardinality.
No order, probability, or choice of enumeration is needed.

`Finpartition.sum_powersetCard_two_mul_pairingSum` computes a weighted pairing sum by the choice of
one block and of a pairing of its complement.
-/

@[expose] public section

open Finset
namespace Finpartition

variable {α : Type*} [DecidableEq α]

/-- The empty set has one pair partition. -/
@[simp] theorem Pairing.card_empty : Fintype.card (Pairing (∅ : Finset α)) = 1 := by
  have : Unique (Finpartition (∅ : Finset α)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
  refine Fintype.card_eq_one_iff.mpr ⟨⟨default, ?_⟩, ?_⟩
  · intro B hB
    have he : (default : Finpartition (∅ : Finset α)) = ⊥ := Subsingleton.elim _ _
    rw [he] at hB
    simp at hB
  · intro y
    apply Subtype.ext
    exact Subsingleton.elim _ _

/-- The empty pairing product is one, for weights in any commutative semiring. -/
@[simp] theorem pairingSum_empty {R : Type*} [CommSemiring R] (w : Finset α → R) :
    pairingSum w (∅ : Finset α) = 1 := by
  have hp (P : Pairing (∅ : Finset α)) : P.val.parts = ∅ :=
    P.val.parts_eq_empty_iff.mpr rfl
  simp only [pairingSum, blockProduct, hp, prod_empty,
    sum_const, card_univ, Pairing.card_empty, one_nsmul]

/-- A pairing sum is the partition transform of the block weight that is set to zero on the blocks
whose cardinality is not two. -/
theorem partitionTransform_ite_card_eq_two {R : Type*} [CommSemiring R] (w : Finset α → R)
    (s : Finset α) :
    partitionTransform (fun B => if B.card = 2 then w B else 0) s = pairingSum w s := by
  rw [partitionTransform, pairingSum_eq_sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs with hP
  · exact Finset.prod_congr rfl fun B hB => ite_eq_left (hP B hB)
  · push Not at hP
    obtain ⟨B, hB, hcard⟩ := hP
    exact Finset.prod_eq_zero hB (ite_eq_right hcard)

/-- A pairing sum over the image of an injective map is the pairing sum of the pulled-back block
weight. -/
theorem pairingSum_map {β R : Type*} [DecidableEq β] [CommSemiring R] (e : α ↪ β)
    (w : Finset β → R) (s : Finset α) :
    pairingSum w (s.map e) = pairingSum (fun B => w (B.map e)) s := by
  simp only [← partitionTransform_ite_card_eq_two, partitionTransform_map, card_map]

/-- Count pairings by choosing the partner of a distinguished element.
This is the constant-weight instance of the existing weighted pairing recursion. -/
theorem Pairing.card_erase (s : Finset α) {a : α} (ha : a ∈ s) :
    Fintype.card (Pairing s) =
      ∑ b ∈ s.erase a, Fintype.card (Pairing ((s.erase a).erase b)) := by
  simpa [pairingSum, Finpartition.blockProduct] using
    (pairingSum_erase (R := ℕ) (fun _ => 1) s ha)

/-- Counting ordered lists and orientations of the blocks of a pairing gives `(2m)!`.
Equivalently, an even set has `(2m)!/(2^m m!)` pair partitions. -/
theorem Pairing.card_mul_two_pow_mul_factorial (m : ℕ) (s : Finset α) (hs : s.card = 2 * m) :
    Fintype.card (Pairing s) * (2 ^ m * m.factorial) = (2 * m).factorial := by
  induction m generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    simp [he]
  | succ m ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < s.card by omega)
    have hres (b : α) (hb : b ∈ s.erase a) :
        ((s.erase a).erase b).card = 2 * m := by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]
      omega
    rw [Pairing.card_erase s ha, pow_succ, Nat.factorial_succ]
    calc
      _ = (2 * (m + 1)) *
          ∑ b ∈ s.erase a, Fintype.card (Pairing ((s.erase a).erase b)) *
            (2 ^ m * m.factorial) := by rw [← sum_mul]; ring
      _ = (2 * (m + 1)) * ∑ b ∈ s.erase a, (2 * m).factorial := by
        congr 1
        exact sum_congr rfl fun b hb => ih _ (hres b hb)
      _ = (2 * (m + 1)) * ((2 * m + 1) * (2 * m).factorial) := by
        simp only [sum_const, smul_eq_mul, card_erase_of_mem ha]
        congr 2
        omega
      _ = (2 * (m + 1)).factorial := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]

/-- The number of pair partitions of any set with `2m` elements. -/
theorem Pairing.card_eq_factorial_div (m : ℕ) (s : Finset α) (hs : s.card = 2 * m) :
    Fintype.card (Pairing s) = (2 * m).factorial / (2 ^ m * m.factorial) := by
  rw [← Pairing.card_mul_two_pow_mul_factorial m s hs]
  exact (Nat.mul_div_cancel _ (by positivity)).symm

/-- The number of pairings of a finite set depends only on its cardinality: for even cardinality
this is `Pairing.card_eq_factorial_div`, for odd cardinality both types are empty. -/
theorem Pairing.card_eq_of_card_eq {s t : Finset α} (h : s.card = t.card) :
    Fintype.card (Pairing s) = Fintype.card (Pairing t) := by
  rcases Nat.even_or_odd' s.card with ⟨m, hm | hm⟩
  · rw [Pairing.card_eq_factorial_div m s hm, Pairing.card_eq_factorial_div m t (h ▸ hm)]
  · have := Pairing.isEmpty_of_odd_card (s := s) ⟨m, hm⟩
    have := Pairing.isEmpty_of_odd_card (s := t) ⟨m, h ▸ hm⟩
    simp

/-- The pairings of `s` in which `a` is paired with `b` are the pairings of `s \ {a, b}`:
the fiber of `Pairing.eraseEquiv` over `b`. -/
theorem Pairing.card_partner_eq (s : Finset α) {a : α} (ha : a ∈ s)
    (b : {b : α // b ∈ s.erase a}) :
    Fintype.card {P : Pairing s // P.partner ha = b} =
      Fintype.card (Pairing ((s.erase a).erase b.val)) :=
  Fintype.card_congr
    (((Pairing.eraseEquiv s a ha).subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype b))

/-- **Uniform partner**: in a set of even cardinality, `a` is paired with each other element in
exactly the `1 / (|s| - 1)` fraction of the pairings, `(|s| - 1) · #{P | P.partner a = b} =
#{pairings}`. -/
theorem Pairing.card_mul_card_partner_eq (s : Finset α) {a : α} (ha : a ∈ s)
    (b : {b : α // b ∈ s.erase a}) :
    (s.card - 1) * Fintype.card {P : Pairing s // P.partner ha = b} =
      Fintype.card (Pairing s) := by
  have hcard (b' : {b : α // b ∈ s.erase a}) :
      Fintype.card {P : Pairing s // P.partner ha = b'} =
        Fintype.card {P : Pairing s // P.partner ha = b} := by
    rw [Pairing.card_partner_eq, Pairing.card_partner_eq]
    refine Pairing.card_eq_of_card_eq ?_
    rw [card_erase_of_mem b'.property, card_erase_of_mem ha, card_erase_of_mem b.property,
      card_erase_of_mem ha]
  calc (s.card - 1) * Fintype.card {P : Pairing s // P.partner ha = b}
      = ∑ _b' : {b : α // b ∈ s.erase a},
          Fintype.card {P : Pairing s // P.partner ha = b} := by
        simp [card_erase_of_mem ha]
    _ = ∑ b' : {b : α // b ∈ s.erase a}, Fintype.card {P : Pairing s // P.partner ha = b'} :=
        sum_congr rfl fun b' _ => (hcard b').symm
    _ = Fintype.card (Pairing s) := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun P : Pairing s => P.partner ha)

/-- Pairings of `s` containing the block `{a, b}` correspond to pairings of `s \ {a, b}`; the
blocks `E'` other than `{a, b}` are kept by this correspondence. -/
theorem Pairing.card_insert_subset_parts (s : Finset α) {a : α} (ha : a ∈ s)
    (b : {b : α // b ∈ s.erase a}) (E' : Finset (Finset α))
    (hE' : ∀ C ∈ E', C ≠ {a, b.val}) :
    Fintype.card {P : Pairing s // insert {a, b.val} E' ⊆ P.val.parts} =
      Fintype.card {Q : Pairing ((s.erase a).erase b.val) // E' ⊆ Q.val.parts} := by
  symm
  refine Fintype.card_of_bijective
    (f := fun Q => ⟨Pairing.insertErasedPair s a ha b Q.val, ?_⟩) ⟨?_, ?_⟩
  · rw [Pairing.insertErasedPair_parts]
    exact insert_subset_insert _ Q.property
  · intro Q₁ Q₂ h
    have hp : (Pairing.insertErasedPair s a ha b Q₁.val).val.parts =
        (Pairing.insertErasedPair s a ha b Q₂.val).val.parts :=
      congrArg (fun P : {P : Pairing s // _} => P.val.val.parts) h
    rw [Pairing.insertErasedPair_parts, Pairing.insertErasedPair_parts] at hp
    refine Subtype.ext (Subtype.ext (Finpartition.ext ?_))
    simpa [erase_insert Q₁.val.pair_notMem_parts, erase_insert Q₂.val.pair_notMem_parts] using
      congrArg (fun t => t.erase {a, b.val}) hp
  · rintro ⟨P, hP⟩
    have hB : {a, b.val} ∈ P.val.parts := hP (mem_insert_self _ _)
    refine ⟨⟨P.erasePair hB, fun C hC => ?_⟩,
      Subtype.ext (Subtype.ext (Finpartition.ext ?_))⟩
    · rw [Pairing.erasePair_parts]
      exact mem_erase.2 ⟨hE' C hC, hP (mem_insert_of_mem hC)⟩
    · dsimp only
      rw [Pairing.insertErasedPair_parts s a ha b, Pairing.erasePair_parts]
      exact insert_erase hB

/-- **Prescribed pairs**: the pairings of `s` containing `k` given pairwise disjoint pairs `E` are
in number the pairings of any set `t` with `2 k` fewer elements,
`#{P | E ⊆ P.parts} = #Pairing t` for `|t| + 2 |E| = |s|`.  Dividing by `#Pairing s`
(`Pairing.card_eq_factorial_div`) gives the probability `(|s| - 2k - 1)!! / (|s| - 1)!!` that a
uniform pairing contains `E`. -/
theorem Pairing.card_subset_parts {s t : Finset α} (E : Finset (Finset α))
    (hE : ∀ B ∈ E, B ⊆ s ∧ B.card = 2) (hdisj : (E : Set (Finset α)).PairwiseDisjoint id)
    (ht : t.card + 2 * E.card = s.card) :
    Fintype.card {P : Pairing s // E ⊆ P.val.parts} = Fintype.card (Pairing t) := by
  induction E using Finset.induction_on generalizing s with
  | empty =>
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun P : Pairing s => empty_subset _)]
    exact Pairing.card_eq_of_card_eq (by simpa using ht.symm)
  | insert B E' hB ih =>
    obtain ⟨hBs, hB2⟩ := hE B (mem_insert_self _ _)
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hB2
    have ha : a ∈ s := hBs (by simp)
    have hb : b ∈ s := hBs (by simp)
    have hne (C : Finset α) (hC : C ∈ E') : C ≠ {a, b} := fun h => hB (h ▸ hC)
    have hout (C : Finset α) (hC : C ∈ E') : a ∉ C ∧ b ∉ C := by
      have hd : Disjoint ({a, b} : Finset α) C :=
        hdisj (mem_coe.2 (mem_insert_self _ _)) (mem_coe.2 (mem_insert_of_mem hC))
          (hne C hC).symm
      exact ⟨fun h => disjoint_left.1 hd (by simp) h, fun h => disjoint_left.1 hd (by simp) h⟩
    have hb' : b ∈ s.erase a := mem_erase.2 ⟨hab.symm, hb⟩
    rw [Pairing.card_insert_subset_parts s ha ⟨b, hb'⟩ E' hne]
    refine ih (fun C hC => ?_) (hdisj.subset (coe_subset.2 (subset_insert _ _))) ?_
    · obtain ⟨hCs, hC2⟩ := hE C (mem_insert_of_mem hC)
      exact ⟨fun x hx => mem_erase.2 ⟨fun h => (hout C hC).2 ((show x = b from h) ▸ hx),
        mem_erase.2 ⟨fun h => (hout C hC).1 (h ▸ hx), hCs hx⟩⟩, hC2⟩
    · rw [card_insert_of_notMem hB] at ht
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega

/-- Each pair `B ⊆ s` of distinct elements is a block of exactly the `1/(|s| - 1)` fraction of the
pairings of `s`. -/
theorem Pairing.card_mul_card_mem_parts {s B : Finset α} (hBs : B ⊆ s) (hB : B.card = 2) :
    (s.card - 1) * Fintype.card {P : Pairing s // B ∈ P.val.parts} = Fintype.card (Pairing s) := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hB
  have ha : a ∈ s := hBs (by simp)
  have hb' : b ∈ s.erase a := mem_erase.2 ⟨hab.symm, hBs (by simp)⟩
  have hcard : ((s.erase a).erase b).card + 2 * ({{a, b}} : Finset (Finset α)).card = s.card := by
    have := card_le_card hBs
    rw [hB] at this
    simp only [card_erase_of_mem hb', card_erase_of_mem ha, card_singleton]
    omega
  have hsub : Fintype.card {P : Pairing s // {a, b} ∈ P.val.parts} =
      Fintype.card (Pairing ((s.erase a).erase b)) := by
    simpa using Pairing.card_subset_parts (s := s) (t := (s.erase a).erase b) {{a, b}}
      (by simpa using ⟨hBs, hB⟩) (by simp) hcard
  rw [hsub, ← Pairing.card_partner_eq s ha ⟨b, hb'⟩]
  exact Pairing.card_mul_card_partner_eq s ha ⟨b, hb'⟩

/-- **Peeling one pair**: the pairings of `s` are `|s| - 1` times as many as the pairings of any
set `t` with two fewer elements. -/
theorem Pairing.card_eq_pred_mul_card {s t : Finset α} (h : t.card + 2 = s.card) :
    Fintype.card (Pairing s) = (s.card - 1) * Fintype.card (Pairing t) := by
  obtain ⟨B, hBs, hB⟩ := exists_subset_card_eq (show 2 ≤ s.card by omega)
  rw [← Pairing.card_mul_card_mem_parts hBs hB]
  have := Pairing.card_subset_parts (s := s) (t := t) {B} (by simpa using ⟨hBs, hB⟩)
    (by simp) (by simpa using h)
  simp only [singleton_subset_iff] at this
  rw [this]

/-- **First moment of a pairing**: for a function `f` of the blocks, the sum of `f` over the
blocks of a uniform pairing of `s` is on average `1/(|s| - 1)` times the sum of `f` over all
pairs of `s`:
`(|s| - 1) · ∑_P ∑_{B ∈ P} f B = #{pairings} · ∑_{B ⊆ s, |B| = 2} f B`.
This is the linearity of expectation behind the expected number of loops, double edges and
short cycles of the configuration model. -/
theorem Pairing.card_sub_one_mul_sum_sum_parts {R : Type*} [CommSemiring R] (s : Finset α)
    (f : Finset α → R) :
    ((s.card - 1 : ℕ) : R) * ∑ P : Pairing s, ∑ B ∈ P.val.parts, f B =
      (Fintype.card (Pairing s) : R) * ∑ B ∈ powersetCard 2 s, f B := by
  have hparts (P : Pairing s) : P.val.parts ⊆ powersetCard 2 s := fun B hB =>
    mem_powersetCard.2 ⟨by simpa using P.val.le hB, P.property B hB⟩
  have hP (P : Pairing s) : ∑ B ∈ P.val.parts, f B =
      ∑ B ∈ powersetCard 2 s, (if B ∈ P.val.parts then (1 : R) else 0) * f B :=
    calc ∑ B ∈ P.val.parts, f B
        = ∑ B ∈ P.val.parts, (if B ∈ P.val.parts then (1 : R) else 0) * f B :=
          sum_congr rfl fun B hB => by simp [hB]
      _ = _ := sum_subset (hparts P) fun B _ hB => by simp [hB]
  have hcount (B : Finset α) : ∑ P : Pairing s, (if B ∈ P.val.parts then (1 : R) else 0) =
      (Fintype.card {P : Pairing s // B ∈ P.val.parts} : R) := by
    rw [sum_boole, Fintype.card_subtype]
  calc ((s.card - 1 : ℕ) : R) * ∑ P : Pairing s, ∑ B ∈ P.val.parts, f B
      = ((s.card - 1 : ℕ) : R) * ∑ B ∈ powersetCard 2 s,
          (Fintype.card {P : Pairing s // B ∈ P.val.parts} : R) * f B := by
        simp_rw [hP, sum_comm (s := (univ : Finset (Pairing s))), ← sum_mul, hcount]
    _ = _ := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun B hB => ?_
        obtain ⟨hBs, hB2⟩ := mem_powersetCard.1 hB
        rw [← mul_assoc, ← Nat.cast_mul, Pairing.card_mul_card_mem_parts hBs hB2]

/-- Two disjoint pairs `B, B'` of `s` are both blocks of exactly the
`1 / ((|s| - 1) (|s| - 3))` fraction of the pairings of `s`. -/
theorem Pairing.card_mul_card_mem_parts_pair {s B B' : Finset α} (hBs : B ⊆ s) (hB : B.card = 2)
    (hB's : B' ⊆ s) (hB' : B'.card = 2) (hdisj : Disjoint B B') :
    (s.card - 1) * (s.card - 3) *
      Fintype.card {P : Pairing s // B ∈ P.val.parts ∧ B' ∈ P.val.parts} =
      Fintype.card (Pairing s) := by
  have hne : B ≠ B' := fun h => by
    subst h
    exact (card_pos.1 (by omega : 0 < B.card)).ne_empty (disjoint_self.1 hdisj)
  have hBB' : B ∪ B' ⊆ s := union_subset hBs hB's
  have hcardU : (B ∪ B').card = 4 := by rw [card_union_of_disjoint hdisj]; omega
  have hle : (B ∪ B').card ≤ s.card := card_le_card hBB'
  have h1 : (s \ B).card + 2 = s.card := by
    rw [card_sdiff_of_subset hBs]; have := card_le_card hBs; omega
  have h2 : ((s \ B) \ B').card + 2 = (s \ B).card := by
    rw [card_sdiff_of_subset (fun x hx => mem_sdiff.2 ⟨hB's hx, fun hxB =>
      disjoint_left.1 hdisj hxB hx⟩)]
    have := card_le_card (show B' ⊆ s \ B from fun x hx => mem_sdiff.2 ⟨hB's hx,
      fun hxB => disjoint_left.1 hdisj hxB hx⟩)
    omega
  have hset : Fintype.card {P : Pairing s // B ∈ P.val.parts ∧ B' ∈ P.val.parts} =
      Fintype.card {P : Pairing s // {B, B'} ⊆ P.val.parts} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun P => by simp [insert_subset_iff])
  have h3 := Pairing.card_subset_parts (s := s) (t := (s \ B) \ B') {B, B'}
    (by intro C hC; rcases mem_insert.1 hC with rfl | hC
        · exact ⟨hBs, hB⟩
        · rw [mem_singleton] at hC
          subst hC
          exact ⟨hB's, hB'⟩)
    (by intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hxy | exact hdisj | exact hdisj.symm)
    (by rw [card_pair hne]; omega)
  rw [hset, h3, Pairing.card_eq_pred_mul_card h1, Pairing.card_eq_pred_mul_card h2]
  rw [← mul_assoc]
  congr 2
  omega

/-- **Second factorial moment of a pairing**: for a function `f` of two blocks, summing `f` over the
ordered pairs of distinct blocks of a uniform pairing of `s` gives, on average, `1 / ((|s| - 1)
(|s| - 3))` times the sum over the ordered pairs of disjoint pairs of `s`:
`(|s| - 1) (|s| - 3) · ∑_P ∑_{B ≠ B' ∈ P} f B B' = #{pairings} · ∑_{B ∩ B' = ∅} f B B'`.
This is the expected number of double edges and of cycles of length two in the configuration
model. -/
theorem Pairing.card_sub_one_mul_card_sub_three_mul_sum_offDiag_parts {R : Type*} [CommSemiring R]
    (s : Finset α) (f : Finset α → Finset α → R) :
    (((s.card - 1) * (s.card - 3) : ℕ) : R) *
        ∑ P : Pairing s, ∑ p ∈ P.val.parts.offDiag, f p.1 p.2 =
      (Fintype.card (Pairing s) : R) *
        ∑ p ∈ {p ∈ (powersetCard 2 s).offDiag | Disjoint p.1 p.2}, f p.1 p.2 := by
  set D := {p ∈ (powersetCard 2 s).offDiag | Disjoint p.1 p.2} with hD
  have hparts (P : Pairing s) : P.val.parts.offDiag ⊆ D := fun p hp => by
    rw [mem_offDiag] at hp
    simp only [hD, mem_filter, mem_offDiag, mem_powersetCard]
    exact ⟨⟨⟨by simpa using P.val.le hp.1, P.property _ hp.1⟩, ⟨by simpa using P.val.le hp.2.1,
      P.property _ hp.2.1⟩, hp.2.2⟩, P.val.disjoint (mem_coe.2 hp.1) (mem_coe.2 hp.2.1) hp.2.2⟩
  have hP (P : Pairing s) : ∑ p ∈ P.val.parts.offDiag, f p.1 p.2 =
      ∑ p ∈ D, (if p.1 ∈ P.val.parts ∧ p.2 ∈ P.val.parts then (1 : R) else 0) * f p.1 p.2 :=
    calc ∑ p ∈ P.val.parts.offDiag, f p.1 p.2
        = ∑ p ∈ P.val.parts.offDiag,
            (if p.1 ∈ P.val.parts ∧ p.2 ∈ P.val.parts then (1 : R) else 0) * f p.1 p.2 :=
          sum_congr rfl fun p hp => by
            rw [mem_offDiag] at hp
            simp [hp.1, hp.2.1]
      _ = _ := sum_subset (hparts P) fun p hpD hp => by
          have hne : p.1 ≠ p.2 := (mem_offDiag.1 (mem_filter.1 hpD).1).2.2
          have : ¬(p.1 ∈ P.val.parts ∧ p.2 ∈ P.val.parts) := fun h => hp
              (mem_offDiag.2 ⟨h.1, h.2, hne⟩)
          simp [this]
  have hcount (p : Finset α × Finset α) :
      ∑ P : Pairing s, (if p.1 ∈ P.val.parts ∧ p.2 ∈ P.val.parts then (1 : R) else 0) =
        (Fintype.card {P : Pairing s // p.1 ∈ P.val.parts ∧ p.2 ∈ P.val.parts} : R) := by
    rw [sum_boole, Fintype.card_subtype]
  calc (((s.card - 1) * (s.card - 3) : ℕ) : R) *
        ∑ P : Pairing s, ∑ p ∈ P.val.parts.offDiag, f p.1 p.2
      = (((s.card - 1) * (s.card - 3) : ℕ) : R) * ∑ p ∈ D,
          (Fintype.card {P : Pairing s // p.1 ∈ P.val.parts ∧ p.2 ∈ P.val.parts} : R) *
              f p.1 p.2 := by
        simp_rw [hP, sum_comm (s := (univ : Finset (Pairing s))), ← sum_mul, hcount]
    _ = _ := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hp1, hdisj⟩ := mem_filter.1 hp
        obtain ⟨h1, h2, -⟩ := mem_offDiag.1 hp1
        obtain ⟨hB, hB2⟩ := mem_powersetCard.1 h1
        obtain ⟨hB', hB2'⟩ := mem_powersetCard.1 h2
        rw [← mul_assoc, ← Nat.cast_mul,
          Pairing.card_mul_card_mem_parts_pair hB hB2 hB' hB2' hdisj]

/-- A pairing of a set with `2 * m` elements has `m` blocks. -/
theorem Pairing.card_parts_of_card_eq {α : Type*} [DecidableEq α] {s : Finset α} {m : ℕ}
    (P : Pairing s) (hs : s.card = 2 * m) : P.val.parts.card = m := by
  have hp := (Finpartition.isPairing_iff.2 P.property).card_eq_two_mul
  omega

/-- Indexing the blocks of a pairing by any equivalence does not change the product of a
block weight. -/
theorem Pairing.prod_equiv_eq_blockProduct {α R ι : Type*} [DecidableEq α] [CommMonoid R]
    [Fintype ι] {s : Finset α} (P : Pairing s) (e : ι ≃ P.val.parts) (w : Finset α → R) :
    (∏ i : ι, w (e i).val) = P.val.blockProduct w := by
  calc
    _ = ∏ B : P.val.parts, w B.val := e.prod_comp (fun B : P.val.parts => w B.val)
    _ = _ := Finset.prod_coe_sort P.val.parts w

/-- The pairings that contain a given block `B` contribute the weight of `B` times the pairing sum
of the complement of `B`. -/
theorem sum_blockProduct_filter_mem_parts {R : Type*} [CommSemiring R] (f : Finset α → R)
    {s B : Finset α} (hBs : B ⊆ s) (hB : B.card = 2) :
    ∑ P : Finpartition s with (∀ C ∈ P.parts, C.card = 2) ∧ B ∈ P.parts, P.blockProduct f =
      f B * pairingSum f (s \ B) := by
  have hne : B ≠ ∅ := fun h => by simp [h] at hB
  rw [pairingSum_eq_sum_filter, mul_sum]
  refine sum_bij' (fun P _ => P.avoid B)
    (fun Q _ => Q.extend hne sdiff_disjoint (sdiff_union_of_subset hBs)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hP2, hBP⟩ := (mem_filter.1 hP).2
    simp only [mem_filter, mem_univ, true_and, P.parts_avoid_of_mem hBP]
    exact fun C hC => hP2 C (mem_of_mem_erase hC)
  · intro Q hQ
    have hQ2 := (mem_filter.1 hQ).2
    simp only [mem_filter, mem_univ, true_and, extend_parts, mem_insert, true_or, and_true]
    rintro C (rfl | hC)
    exacts [hB, hQ2 C hC]
  · intro P hP
    refine Finpartition.ext ?_
    have hBP := (mem_filter.1 hP).2.2
    rw [extend_parts, P.parts_avoid_of_mem hBP, insert_erase hBP]
  · intro Q _
    refine Finpartition.ext ?_
    rw [parts_avoid_of_mem _ (by simp), extend_parts,
      erase_insert (Q.notMem_parts_of_disjoint hne sdiff_disjoint)]
  · intro P hP
    exact P.blockProduct_eq_mul_blockProduct_avoid (mem_filter.1 hP).2.2 f

/-- **A pairing sum by the choice of one block.** Every pairing of a set with `2 m` elements has `m`
blocks, so it is counted `m` times if one first chooses a block and then a pairing of the rest. -/
theorem sum_powersetCard_two_mul_pairingSum {R : Type*} [CommSemiring R] (f : Finset α → R)
    {s : Finset α} {m : ℕ} (hs : s.card = 2 * m) :
    ∑ B ∈ powersetCard 2 s, f B * pairingSum f (s \ B) = m * pairingSum f s := by
  have h (B) (hB : B ∈ powersetCard 2 s) : f B * pairingSum f (s \ B) =
      ∑ P : Finpartition s with ∀ C ∈ P.parts, C.card = 2,
        if B ∈ P.parts then P.blockProduct f else 0 := by
    obtain ⟨hBs, hB2⟩ := mem_powersetCard.1 hB
    rw [← sum_blockProduct_filter_mem_parts f hBs hB2, ← filter_filter, sum_filter]
  rw [sum_congr rfl h, sum_comm, pairingSum_eq_sum_filter, mul_sum]
  refine sum_congr rfl fun P hP => ?_
  have hP2 := (mem_filter.1 hP).2
  have hsub : P.parts ⊆ powersetCard 2 s := fun B hB =>
    mem_powersetCard.2 ⟨P.subset hB, hP2 B hB⟩
  have hcard : P.parts.card = m := Pairing.card_parts_of_card_eq ⟨P, hP2⟩ hs
  rw [sum_ite_mem, inter_eq_right.2 hsub, sum_const]
  rw [hcard, nsmul_eq_mul]

end Finpartition
