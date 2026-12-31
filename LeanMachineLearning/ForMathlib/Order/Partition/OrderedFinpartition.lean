/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransform
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Ordered finite partitions and finite partitions

Mathlib's `OrderedFinpartition n` lists the parts of a partition of `Fin n` by increasing maximum.
Forgetting the order gives a bijection with the finite partitions of `Fin n`. It turns the sums in
the Faà di Bruno formula into sums over `Finpartition`.

## Main definitions

* `OrderedFinpartition.toFinpartition`, `OrderedFinpartition.ofFinpartition`: the two maps.
* `OrderedFinpartition.orderedFinpartitionEquiv`: the bijection.
-/

@[expose] public section

namespace OrderedFinpartition

variable {n : ℕ}

/-- The finite partition of `Finset.univ : Finset (Fin n)` obtained from an ordered
finpartition by forgetting the ordering of its parts.  Each part of the ordered finpartition is
sent to the finset `{emb m r | r}`. -/
noncomputable def toFinpartition (n : ℕ) (c : OrderedFinpartition n) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  let parts : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin c.length)).image (fun m : Fin c.length =>
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m))
  refine Finpartition.ofExistsUnique parts (fun A hA => Finset.subset_univ A) ?_ ?_
  · intro a ha
    rcases c.cover a with ⟨m, r, hr⟩
    refine ⟨(Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m), ?_, ?_⟩
    · constructor
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
      · exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
    · intro t ht
      rcases ht with ⟨ht_mem, hat⟩
      rcases Finset.mem_image.mp ht_mem with ⟨m', hm', rfl⟩
      rcases Finset.mem_image.mp hat with ⟨r', hr', hr'eq⟩
      have hm_eq : m = m' := by
        by_contra hne
        have hdisj : Disjoint (Set.range (c.emb m)) (Set.range (c.emb m')) :=
          c.disjoint (Set.mem_univ m) (Set.mem_univ m') hne
        exact (Set.disjoint_iff_forall_ne.mp hdisj) (show a ∈ Set.range (c.emb m) from ⟨r, hr⟩)
          (show a ∈ Set.range (c.emb m') from ⟨r', hr'eq⟩) rfl
      subst hm_eq
      rfl
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨m, hm, himg⟩
    have hne : ((Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m)).Nonempty := by
      exact ⟨c.emb m ⟨0, c.partSize_pos m⟩,
        Finset.mem_image.mpr ⟨⟨0, c.partSize_pos m⟩, Finset.mem_univ _, rfl⟩⟩
    rw [himg] at hne
    exact Finset.not_nonempty_empty hne

/-- The parts of a finite partition of `Fin n`, sorted by their greatest element: the `m`-th one is
the part of the `m`-th point which is the greatest point of its part. -/
noncomputable def sortedParts (P : Finpartition (Finset.univ : Finset (Fin n)))
    (m : Fin P.parts.card) : Finset (Fin n) :=
  P.part (Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le m)

/-- Each sorted part is a part of `P`. -/
lemma sortedParts_mem (P : Finpartition (Finset.univ : Finset (Fin n)))
    (m : Fin P.parts.card) : sortedParts P m ∈ P.parts :=
  P.part_mem.2 (Finset.mem_univ _)

/-- The greatest elements of the sorted parts are strictly increasing. -/
private lemma sortedParts_max_strictMono (P : Finpartition (Finset.univ : Finset (Fin n))) :
    StrictMono fun m => (sortedParts P m).max' (P.nonempty_of_mem_parts (sortedParts_mem P m)) := by
  have hmax (m : Fin P.parts.card) :
      (sortedParts P m).max' (P.nonempty_of_mem_parts (sortedParts_mem P m)) =
        Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le m := by
    have hmem := Finset.orderEmbOfFin_mem _ P.card_filter_forall_mem_part_le m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact (Finset.max'_eq_iff _ _ _).2 ⟨P.mem_part (Finset.mem_univ _), hmem⟩
  simpa only [hmax] using
    (Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le).strictMono

/-- Distinct indices give distinct sorted parts. -/
lemma sortedParts_injective (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Injective (sortedParts P) := fun m m' h =>
  (sortedParts_max_strictMono P).injective (by simp only [h])

/-- Every part of `P` appears among the sorted parts. -/
lemma sortedParts_surj (P : Finpartition (Finset.univ : Finset (Fin n)))
    {A : Finset (Fin n)} (hA : A ∈ P.parts) : ∃ m, sortedParts P m = A := by
  have hne := P.nonempty_of_mem_parts hA
  have hpart : P.part (A.max' hne) = A := P.part_eq_of_mem hA (A.max'_mem hne)
  have hmem : A.max' hne ∈ Set.range
      (Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le) := by
    rw [Finset.range_orderEmbOfFin]
    simpa [hpart] using fun y hy => A.le_max' y hy
  obtain ⟨m, hm⟩ := hmem
  exact ⟨m, by rw [sortedParts, hm, hpart]⟩

/-- The ordered finpartition of `Fin n` whose parts are the parts of `P` sorted by increasing
maximum element, each part enumerated in increasing order. -/
noncomputable def ofFinpartition (P : Finpartition (Finset.univ : Finset (Fin n))) :
    OrderedFinpartition n where
  length := P.parts.card
  partSize := fun m => (sortedParts P m).card
  partSize_pos := fun m => Finset.card_pos.mpr (P.nonempty_of_mem_parts (sortedParts_mem P m))
  emb := fun m => Finset.orderEmbOfFin (sortedParts P m) rfl
  emb_strictMono := fun m => (Finset.orderEmbOfFin (sortedParts P m) rfl).strictMono
  parts_strictMono := by
    intro m₁ m₂ hm₁₂
    have hpos₁ : 0 < (sortedParts P m₁).card :=
      Finset.card_pos.mpr (P.nonempty_of_mem_parts (sortedParts_mem P m₁))
    have hpos₂ : 0 < (sortedParts P m₂).card :=
      Finset.card_pos.mpr (P.nonempty_of_mem_parts (sortedParts_mem P m₂))
    -- the last element of each part is its maximum, and the maxima are strictly increasing.
    calc
      (Finset.orderEmbOfFin (sortedParts P m₁) rfl)
          ⟨(sortedParts P m₁).card - 1, Nat.sub_one_lt_of_lt hpos₁⟩
          = (sortedParts P m₁).max' (P.nonempty_of_mem_parts (sortedParts_mem P m₁)) := by
        simpa using (Finset.orderEmbOfFin_last
          (rfl : (sortedParts P m₁).card = (sortedParts P m₁).card) hpos₁)
      _ < (sortedParts P m₂).max' (P.nonempty_of_mem_parts (sortedParts_mem P m₂)) := by
        exact sortedParts_max_strictMono P hm₁₂
      _ = (Finset.orderEmbOfFin (sortedParts P m₂) rfl)
          ⟨(sortedParts P m₂).card - 1, Nat.sub_one_lt_of_lt hpos₂⟩ := by
        simpa using ((Finset.orderEmbOfFin_last
          (rfl : (sortedParts P m₂).card = (sortedParts P m₂).card) hpos₂).symm)
  disjoint := by
    intro m hm m' hm' hne
    simp only [Function.onFun, Finset.range_orderEmbOfFin, Finset.disjoint_coe]
    exact P.disjoint (sortedParts_mem P m) (sortedParts_mem P m') ((sortedParts_injective P).ne hne)
  cover := by
    intro a
    obtain ⟨m, hm⟩ := sortedParts_surj P (P.part_mem.2 (Finset.mem_univ a))
    refine ⟨m, ?_⟩
    rw [Finset.range_orderEmbOfFin, hm]
    exact P.mem_part (Finset.mem_univ a)

/-- The parts of `toFinpartition c` are exactly the ranges of the embeddings of `c`. -/
lemma toFinpartition_parts (c : OrderedFinpartition n) :
    (toFinpartition n c).parts =
      (Finset.univ : Finset (Fin c.length)).image (fun m : Fin c.length =>
        (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m)) := rfl

/-- The ranges of the embeddings of `c` are pairwise distinct, so they index the parts of
`toFinpartition c` injectively. -/
lemma toFinpartition_parts_injective (c : OrderedFinpartition n) :
    Function.Injective (fun m : Fin c.length =>
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m)) := by
  intro m m' h
  dsimp only at h
  have hmem : c.emb m ⟨0, c.partSize_pos m⟩ ∈
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m) :=
    Finset.mem_image.mpr ⟨⟨0, c.partSize_pos m⟩, Finset.mem_univ _, rfl⟩
  rw [h] at hmem
  rcases Finset.mem_image.mp hmem with ⟨r', hr', hr'eq⟩
  exact congrArg Sigma.fst
    (c.emb_injective (a₁ := ⟨m, ⟨0, c.partSize_pos m⟩⟩) (a₂ := ⟨m', r'⟩)
      (by simp [hr'eq]))

/-- The number of parts of `toFinpartition c` is the length of `c`. -/
lemma toFinpartition_parts_card (c : OrderedFinpartition n) :
    (toFinpartition n c).parts.card = c.length := by
  rw [toFinpartition_parts, Finset.card_image_of_injective (Finset.univ : Finset (Fin c.length))
    (toFinpartition_parts_injective c)]
  simp

/-- `toFinpartition` undoes `ofFinpartition`: reconstructing a finite partition from its sorted
parts gives back `P` itself. -/
lemma toFinpartition_ofFinpartition (P : Finpartition (Finset.univ : Finset (Fin n))) :
    toFinpartition n (ofFinpartition P) = P := by
  apply Finpartition.ext
  rw [toFinpartition_parts]
  -- each part `{emb m r | r}` of `ofFinpartition P` is the sorted part `sortedParts P m`
  have hpart (m : Fin (ofFinpartition P).length) :
      Finset.univ.image ((ofFinpartition P).emb m) = sortedParts P m :=
    Finset.image_orderEmbOfFin_univ (sortedParts P m) rfl
  simp only [hpart]
  ext A
  constructor
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨m, hm, rfl⟩
    exact sortedParts_mem P m
  · intro hA
    rcases sortedParts_surj P hA with ⟨m, hm⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩

/-- An ordered finite partition is determined by the ranges of its embeddings. -/
private lemma eq_of_range_emb_eq {c c' : OrderedFinpartition n} (h : c.length = c'.length)
    (hrange : ∀ m, Set.range (c.emb m) = Set.range (c'.emb (Fin.cast h m))) : c = c' := by
  obtain ⟨l, p, hp, e, he, hs, hd, hc⟩ := c
  obtain ⟨l', p', hp', e', he', hs', hd', hc'⟩ := c'
  obtain rfl : l = l' := h
  obtain rfl : p = p' := funext fun m => by
    simpa [Set.ncard_range_of_injective, (he m).injective, (he' m).injective] using
      congrArg Set.ncard (hrange m)
  obtain rfl : e = e' := funext fun m => ((he m).range_inj_of_wellFoundedLT (he' m)).1 (hrange m)
  rfl

/-- The sorted parts of the partition given by `c` are the ranges of the embeddings of `c`, in the
same order. -/
private lemma sortedParts_toFinpartition (c : OrderedFinpartition n) (m : Fin c.length) :
    sortedParts (toFinpartition n c) (Fin.cast (toFinpartition_parts_card c).symm m) =
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m) := by
  let P := toFinpartition n c
  -- the greatest point of the `m`-th range
  let top (m : Fin c.length) : Fin n :=
    c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩
  have hpart (m : Fin c.length) :
      P.part (top m) = (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m) :=
    P.part_eq_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have htop : top = Finset.orderEmbOfFin _
      (P.card_filter_forall_mem_part_le.trans (toFinpartition_parts_card c)) := by
    refine Finset.orderEmbOfFin_unique _ (fun m => ?_) c.parts_strictMono
    simpa [hpart] using fun r : Fin (c.partSize m) =>
      (c.emb_strictMono m).monotone (Nat.le_pred_of_lt r.isLt)
  rw [← hpart m, htop, sortedParts]
  exact congrArg P.part (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl)

/-- `ofFinpartition` undoes `toFinpartition`: sorting the parts of `toFinpartition c` by their
greatest elements and enumerating them again recovers `c`. -/
lemma ofFinpartition_toFinpartition (c : OrderedFinpartition n) :
    ofFinpartition (toFinpartition n c) = c :=
  eq_of_range_emb_eq (toFinpartition_parts_card c) fun m => by
    refine (Finset.range_orderEmbOfFin (sortedParts (toFinpartition n c) m) rfl).trans ?_
    refine (congrArg (fun s : Finset (Fin n) => (s : Set (Fin n)))
      (sortedParts_toFinpartition c (Fin.cast (toFinpartition_parts_card c) m))).trans ?_
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl

/-- The Möbius coefficient of `toFinpartition c` is `(-1)^(c.length - 1) * (c.length - 1)!`,
which is exactly the value of the `c.length`-th derivative of `Real.log` at `1`. -/
lemma toFinpartition_cumulantCoefficient (c : OrderedFinpartition n) :
    (toFinpartition n c).cumulantCoefficient =
      (-1 : ℝ) ^ (c.length - 1) * ((c.length - 1).factorial : ℝ) := by
  rw [Finpartition.cumulantCoefficient, toFinpartition_parts_card]

/-- The product over the parts of `toFinpartition c` of a block weight equals the product over
the blocks `j` of the same weight applied to the range of the `j`-th embedding. -/
lemma toFinpartition_blockProduct (c : OrderedFinpartition n) (f : Finset (Fin n) → ℝ) :
    ∏ B ∈ (toFinpartition n c).parts, f B =
      ∏ j : Fin c.length, f ((Finset.univ : Finset (Fin (c.partSize j))).image (c.emb j)) := by
  simpa [toFinpartition_parts] using Finset.prod_image (toFinpartition_parts_injective c).injOn

/-- `OrderedFinpartition n` and `Finpartition (Finset.univ : Finset (Fin n))` are in bijection:
`toFinpartition` forgets the ordering of the parts, `ofFinpartition` sorts them by maximum. -/
noncomputable def orderedFinpartitionEquiv (n : ℕ) :
    OrderedFinpartition n ≃ Finpartition (Finset.univ : Finset (Fin n)) where
  toFun := toFinpartition n
  invFun := ofFinpartition
  left_inv := ofFinpartition_toFinpartition
  right_inv := toFinpartition_ofFinpartition

end OrderedFinpartition
