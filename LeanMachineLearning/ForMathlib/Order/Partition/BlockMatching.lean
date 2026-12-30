/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransform

/-!
# Partitions of a disjoint union and matchings of blocks

Let `A` and `B` be disjoint finite sets. A partition of `A ∪ B` restricts to a partition `π` of `A`
and a partition `σ` of `B`, and it is determined by them together with a partial matching of the
blocks of `π` with the blocks of `σ`: matched blocks are the two halves of a block that meets both
sets.

## Main definitions

* `Finpartition.Matching`: a partial matching between the blocks of two finite partitions.
* `Finpartition.Matching.glue`: the partition of `A ∪ B` given by a matching.
* `Finpartition.Matching.ofFinpartition`: the matching given by a partition of `A ∪ B`.

## Main results

* `Finpartition.Matching.glue_ofFinpartition`, `Finpartition.Matching.glue_injective`: gluing is a
  bijection.
* `Finpartition.Matching.card_filter_card_S_eq`: the number of matchings with `m` pairs.
* `Finpartition.cumulantTransform_eq_sum_matching`: the cumulant transform of `A ∪ B` as a sum over
  the partitions of `A` and `B` and their matchings.
-/

@[expose] public section

open scoped BigOperators

namespace Finpartition

variable {α β R : Type*} [DecidableEq α]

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

/-- Exchanging the two partitions does not change the blocks of the glued partition. -/
lemma glueParts_symm (M : Matching π σ) : M.symm.glueParts = M.glueParts := by
  rw [glueParts, glueParts, Finset.union_comm (σ.parts \ _)]
  congr 1
  ext t
  simp only [Finset.mem_image, Finset.mem_attach, true_and]
  exact M.e.symm.exists_congr fun q => by
    rw [M.e.apply_symm_apply, Finset.union_comm]
    rfl

/-- Every point of `A` lies in exactly one block of the glued matching.

Informal proof: the unique block `π.part x` is either matched (in `M.S`) or not.  If it is matched
to `q := M.e ⟨π.part x, _⟩`, the merged block `π.part x ∪ q` is the only block containing `x`: any
other block containing `x` would have to equal `π.part x`, or lie in `B`, or come from a matched
pair whose `π`-side is `π.part x`.  If it is not matched, `π.part x` is the only one. -/
private lemma existsUnique_mem_glueParts_left (M : Matching π σ) (hAB : Disjoint A B) {x : α}
    (hxA : x ∈ A) : ∃! t, t ∈ M.glueParts ∧ x ∈ t := by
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

/-- Every point of `A ∪ B` lies in exactly one block of the glued matching.  The case `x ∈ B` is the
case `x ∈ A` for the matching with the two partitions exchanged. -/
lemma existsUnique_mem_glueParts (M : Matching π σ) (hAB : Disjoint A B) :
    ∀ x ∈ A ∪ B, ∃! t, t ∈ M.glueParts ∧ x ∈ t := fun _ hx =>
  (Finset.mem_union.1 hx).elim (M.existsUnique_mem_glueParts_left hAB) fun hxB =>
    M.glueParts_symm ▸ M.symm.existsUnique_mem_glueParts_left hAB.symm hxB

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
  rw [hcard, Finset.card_sdiff_of_subset M.hS, Finset.card_sdiff_of_subset M.hT]
  rw [Finset.card_image_of_injOn (fun s1 hs1 s2 hs2 h => M.injOn_mergeMap hAB (Set.mem_univ s1)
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
    rw [Finpartition.blockProduct, glue_parts, glueParts]
    rw [Finset.prod_union (M.disjoint_unmatched_merged hAB),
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
