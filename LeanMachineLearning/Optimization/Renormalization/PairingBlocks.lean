/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.PairingOrderings
public import LeanMachineLearning.ForMathlib.Data.Fintype.DisjointTransversal

/-!
# Pairings as indexed disjoint blocks

An indexed family of disjoint two-element sets covering `s` specifies a pairing together
with an ordering of its blocks. The index type can be any finite type. This is the finite
enumeration bridge needed when a derivative expansion initially produces tuples of pairs.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace Finpartition

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- The parts of a partition, listed by a bijection with an index type. -/
theorem image_equiv_parts {s : Finset α} (P : Finpartition s) (e : ι ≃ P.parts) :
    univ.image (fun i => (e i).val) = P.parts := by
  ext B
  simp only [mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨i, rfl⟩; exact (e i).property, fun hB => ⟨e.symm ⟨B, hB⟩, by simp⟩⟩

/-- An indexed family of disjoint nonempty sets lists the parts of a partition of its union.
For partitions of a whole finite type, Tau Ceti describes the same labelled partitions by
surjections in `Finpartition.labelledEquivSurjective`. -/
theorem exists_equiv_parts_of_pairwise_disjoint {s : Finset α} (b : ι → Finset α)
    (hne : ∀ i, (b i).Nonempty) (hd : Pairwise fun i j => Disjoint (b i) (b j))
    (hcover : univ.biUnion b = s) :
    ∃ (P : Finpartition s) (e : ι ≃ P.parts), ∀ i, (e i).val = b i := by
  have hinj : Function.Injective b := fun i j h => by
    by_contra hij
    have hij := hd hij
    simp only [h, disjoint_self_iff_empty] at hij
    exact (hne j).ne_empty hij
  let P : Finpartition s :=
    { parts := univ.image b
      supIndep := by
        rw [supIndep_iff_pairwiseDisjoint, coe_image, coe_univ, Set.image_univ]
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
        exact hd fun hij => h (congrArg b hij)
      sup_parts := by rw [sup_image, Function.id_comp, sup_eq_biUnion, hcover]
      bot_notMem := by
        simp only [bot_eq_empty, mem_image, mem_univ, true_and, not_exists]
        exact fun i => (hne i).ne_empty }
  exact ⟨P, Equiv.ofBijective (fun i => ⟨b i, mem_image_of_mem b (mem_univ i)⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨B, hB⟩ => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hB
      exact ⟨i, rfl⟩⟩, fun _ => rfl⟩

/-- A pairing with an indexed ordering of its parts is exactly an indexed family of
disjoint two-element blocks covering the set. No linear order on the ambient set is needed.
The equivalence retains the block ordering needed to reindex finite sums; it reuses the
existing pairing type rather than introducing another representation as a named type. -/
noncomputable def Pairing.equivOrderedBlocks (s : Finset α) :
    (Σ P : Pairing s, ι ≃ P.val.parts) ≃
      {b : ι → Finset α // (∀ i, (b i).card = 2) ∧
        (Pairwise fun i j => Disjoint (b i) (b j)) ∧ univ.biUnion b = s} := by
  refine Equiv.ofBijective (fun Pe => ⟨fun i => (Pe.2 i).val,
    fun i => Pe.1.property _ (Pe.2 i).property,
    fun i j hij => Pe.1.val.disjoint (Pe.2 i).property (Pe.2 j).property
      fun h => hij (Pe.2.injective (Subtype.ext h)), ?_⟩) ⟨?_, ?_⟩
  · refine Eq.trans ?_ Pe.1.val.biUnion_parts
    simp only [← Pe.1.val.image_equiv_parts Pe.2, image_biUnion, id]
  · rintro ⟨P, e⟩ ⟨Q, d⟩ h
    have hb (i : ι) : (e i).val = (d i).val := congrFun (congrArg Subtype.val h) i
    obtain rfl : P = Q := Subtype.ext <| Finpartition.ext <| by
      rw [← P.val.image_equiv_parts e, ← Q.val.image_equiv_parts d]
      simp only [hb]
    obtain rfl : e = d := Equiv.ext fun i => Subtype.ext (hb i)
    rfl
  · rintro ⟨b, hc, hd, hcover⟩
    obtain ⟨P, e, he⟩ := exists_equiv_parts_of_pairwise_disjoint b
      (fun i => card_pos.1 (by rw [hc]; decide)) hd hcover
    refine ⟨⟨⟨P, fun B hB => ?_⟩, e⟩, Subtype.ext (funext he)⟩
    rw [← hc (e.symm ⟨B, hB⟩), ← he, e.apply_symm_apply]

/-- The equivalence retains the specified block at each index. -/
@[simp] theorem Pairing.equivOrderedBlocks_apply (s : Finset α)
    (Pe : Σ P : Pairing s, ι ≃ P.val.parts) (i : ι) :
    ((Pairing.equivOrderedBlocks s) Pe).val i = (Pe.2 i).val := rfl

/-- Disjoint two-element blocks covering a set specify a unique pairing and block ordering.
This is the inverse characterization needed to recover a pairing from derivative tuples. -/
theorem existsUnique_pairing_ordering (s : Finset α) (b : ι → Finset α)
    (hc : ∀ i, (b i).card = 2) (hd : Pairwise fun i j => Disjoint (b i) (b j))
    (hcover : univ.biUnion b = s) :
    ∃! Pe : Σ P : Pairing s, ι ≃ P.val.parts, ∀ i, (Pe.2 i).val = b i := by
  let e := Pairing.equivOrderedBlocks (ι := ι) s
  let B := (⟨b, hc, hd, hcover⟩ :
    {b : ι → Finset α // (∀ i, (b i).card = 2) ∧
      (Pairwise fun i j => Disjoint (b i) (b j)) ∧ univ.biUnion b = s})
  refine ⟨e.symm B, ?_, ?_⟩
  · intro i
    exact congrFun (congrArg Subtype.val (e.apply_symm_apply B)) i
  · intro Pe hPe
    apply e.injective
    apply Subtype.ext
    funext i
    exact (hPe i).trans (congrFun (congrArg Subtype.val (e.apply_symm_apply B)) i).symm

omit [Fintype ι] in
/-- Grouping a bijection to pairs of endpoint positions gives a unique pairing and block
ordering. The Boolean component orients a block, and is forgotten in this characterization. -/
theorem existsUnique_pairing_ordering_of_equiv [Fintype α] (e : α ≃ ι × Bool) :
    ∃! Pe : Σ P : Pairing (univ : Finset α), ι ≃ P.val.parts, ∀ i v,
      v ∈ (Pe.2 i).val ↔ (e v).1 = i := by
  let : Fintype ι := Fintype.ofInjective (fun i => e.symm (i, true))
    (fun _ _ h => congrArg Prod.fst (e.symm.injective h))
  let b : ι → Finset α := fun i => {e.symm (i, true), e.symm (i, false)}
  have hc (i) : (b i).card = 2 := by
    apply card_pair
    intro h
    have := e.symm.injective h
    simp at this
  have hd : Pairwise fun i j => Disjoint (b i) (b j) := by
    intro i j hij
    rw [disjoint_left]
    intro x hx hy
    simp only [b, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    all_goals exact hij (congrArg Prod.fst (e.symm.injective hy))
  have hm (i : ι) (v : α) : v ∈ b i ↔ (e v).1 = i := by
    simp only [b, mem_insert, mem_singleton, e.eq_symm_apply]
    constructor
    · rintro (h | h) <;> exact congrArg Prod.fst h
    · intro hi
      cases hb : (e v).2
      · exact Or.inr (Prod.ext hi hb)
      · exact Or.inl (Prod.ext hi hb)
  have hcover : univ.biUnion b = (univ : Finset α) := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, hm, iff_true]
    exact ⟨(e v).1, rfl⟩
  obtain ⟨Pe, hPe, hu⟩ := existsUnique_pairing_ordering univ b hc hd hcover
  refine ⟨Pe, ?_, ?_⟩
  · intro i v
    rw [hPe]
    exact hm i v
  · intro Q hQ
    apply hu Q
    intro i
    ext v
    exact (hQ i v).trans (hm i v).symm

/-- Pairs with pairwise distinct endpoints have pairwise disjoint endpoint sets. -/
theorem pairwise_disjoint_pair_endpoints {κ γ : Type*} (pairMap : κ → γ × γ)
    (hdisj : ∀ u v : κ, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) :
    Pairwise fun u v =>
      Disjoint ({(pairMap u).1, (pairMap u).2} : Set γ) {(pairMap v).1, (pairMap v).2} := by
  intro u v huv
  simpa only [Set.disjoint_insert_left, Set.disjoint_singleton_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or, and_assoc] using hdisj u v huv

omit [Fintype ι] in
/-- A tuple in an ordered-pairing class chooses exactly one endpoint of each disjoint pair.
The Boolean choices record whether the first endpoint was chosen, and the endpoint bijection
respects the given block ordering. The ambient endpoint type need not be finite. -/
theorem exists_endpoint_choices_of_pairing_fiber {κ γ : Type*}
    [Fintype κ] [DecidableEq κ] [DecidableEq γ]
    (pairMap : κ → γ × γ) (hxy : ∀ v, (pairMap v).1 ≠ (pairMap v).2)
    (hdisj : ∀ u v : κ, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (Pe : Σ P : Pairing (univ : Finset κ), ι ≃ P.val.parts) (p : ι → γ × γ)
    (hp : ∀ i v, v ∈ (Pe.2 i).val ↔
      (p i).1 ∈ ({(pairMap v).1, (pairMap v).2} : Finset γ) ∨
      (p i).2 ∈ ({(pairMap v).1, (pairMap v).2} : Finset γ)) :
    ∃ (e : κ ≃ ι × Bool) (b : κ → Bool),
      (∀ v, (if (e v).2 then (p (e v).1).1 else (p (e v).1).2) =
        if b v then (pairMap v).1 else (pairMap v).2) ∧
      (∀ i v, v ∈ (Pe.2 i).val → (e v).1 = i) ∧
      (∀ i v, v ∈ (Pe.2 i).val →
        (b v = true ↔ (pairMap v).1 ∈ ({(p i).1, (p i).2} : Finset γ))) := by
  let : Fintype ι := Fintype.ofEquiv Pe.1.val.parts Pe.2.symm
  let S : κ → Set γ := fun v => {(pairMap v).1, (pairMap v).2}
  let endpoint : ι × Bool → γ := fun j => if j.2 then (p j.1).1 else (p j.1).2
  have hmem (i : ι) (v : κ) (hv : v ∈ (Pe.2 i).val) : ∃ c, endpoint (i, c) ∈ S v := by
    rcases (hp i v).mp hv with hv | hv
    · exact ⟨true, by simpa [endpoint, S] using hv⟩
    · exact ⟨false, by simpa [endpoint, S] using hv⟩
  have hhit (v : κ) : ∃ j, endpoint j ∈ S v := by
    obtain ⟨c, hc⟩ := hmem (Pe.2.symm ⟨Pe.1.val.part v, Pe.1.val.part_mem.mpr (mem_univ v)⟩) v
      (by simp)
    exact ⟨_, hc⟩
  have hc : Fintype.card κ = Fintype.card (ι × Bool) := by
    have hc := (Finpartition.isPairing_iff.2 Pe.1.property).card_eq_two_mul
    rwa [← Fintype.card_coe Pe.1.val.parts, ← Fintype.card_congr Pe.2, card_univ, mul_comm,
      ← Fintype.card_bool, ← Fintype.card_prod] at hc
  obtain ⟨e, he, _⟩ := exists_equiv_of_pairwiseDisjoint_of_hits S endpoint hc
    (pairwise_disjoint_pair_endpoints pairMap hdisj) hhit
  have hi (i : ι) (v : κ) (hv : v ∈ (Pe.2 i).val) : (e v).1 = i := by
    obtain ⟨c, hc⟩ := hmem i v hv
    rw [(he v (i, c)).mp hc]
  -- `b v` records whether the endpoint chosen in the pair `v` is the first one.
  refine ⟨e, fun v => decide ((pairMap v).1 = endpoint (e v)), fun v => ?_, hi, fun i v hv => ?_⟩
  · rcases (he v (e v)).mpr rfl with h | h
    · exact h.trans (ite_eq_left (by simp [h])).symm
    · rw [Set.mem_singleton_iff] at h
      exact h.trans (ite_eq_right (by simp [h, hxy v])).symm
  · have hfirst (c : Bool) (h : (pairMap v).1 = endpoint (i, c)) :
        (pairMap v).1 = endpoint (e v) := by
      rw [(he v (i, c)).mp (h ▸ Set.mem_insert _ _), ← h]
    rw [decide_eq_true_iff, mem_insert, mem_singleton]
    constructor
    · intro h
      rw [h, ← hi i v hv]
      cases hc : (e v).2 <;> simp [endpoint, hc]
    · rintro (h | h)
      · exact hfirst true h
      · exact hfirst false h

/-- Multiplying element weights inside each part is the product over the partitioned set.
The weights take values in an arbitrary commutative monoid. -/
theorem prod_parts {M : Type*} [CommMonoid M] {s : Finset α}
    (P : Finpartition s) (f : α → M) :
    (∏ B ∈ P.parts, ∏ v ∈ B, f v) = ∏ v ∈ s, f v := by
  calc
    _ = ∏ v ∈ P.parts.biUnion id, f v := (prod_biUnion P.disjoint).symm
    _ = _ := by rw [P.biUnion_parts]

end Finpartition
