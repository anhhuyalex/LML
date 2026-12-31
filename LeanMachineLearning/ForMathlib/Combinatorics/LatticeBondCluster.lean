/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.BoxTranslates
public import LeanMachineLearning.ForMathlib.Combinatorics.ClusterDecomposition
public import LeanMachineLearning.ForMathlib.RingTheory.MvPowerSeries.LogSupport

/-!
# Cluster expansion of the bonds of a box

A bond `(x, i)` of the lattice `ι → ℤ` joins the sites `x` and `x + Pi.single i 1`. Take a weight
`w` on finite sets of bonds which is translation invariant and factorizes over sets of bonds which
share no site, and one variable `X (t i)` for the bonds of direction `i`. The logarithm of the
partition function of the bonds of a box of sides `n` depends on `n`, but its alternating sum over
the boxes of sides `n i` and `n i - 1` does not, in every degree whose exponent of the variable of
direction `i` is smaller than the side `n i`.

## Main results

* `Finset.exists_sum_neg_one_pow_card_mul_coeff_logOf_box`: the alternating sum over the boxes is
  constant.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.2, the count of the placements of a
  connected support. The statement here is for a general weight and any dimension.
-/

public section

open MvPowerSeries

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sites of a set of bonds. -/
local notation "V[" C "]" =>
  (Finset.biUnion C fun b : (ι → ℤ) × ι ↦
    ({Prod.fst b, Prod.fst b + Pi.single (Prod.snd b) (1 : ℤ)} : Finset (ι → ℤ)) :
    Finset (ι → ℤ))

/-- The translation of bonds by `v`. -/
local notation "τ[" v "]" =>
  Function.Embedding.prodMap (Equiv.toEmbedding (Equiv.addLeft v)) (Function.Embedding.refl ι)

/-- The bonds of the box of sides `n`. -/
local notation "B[" n "]" =>
  (Finset.filter (fun b : (ι → ℤ) × ι ↦ Prod.fst b + Pi.single (Prod.snd b) (1 : ℤ) ∈
      Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i))
    (Finset.product (Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i)) Finset.univ) :
    Finset ((ι → ℤ) × ι))

private lemma sites_map (v : ι → ℤ) (C : Finset ((ι → ℤ) × ι)) :
    V[C.map τ[v]] = V[C].image (v + ·) := by
  ext x
  simp only [mem_biUnion, mem_map, mem_image, mem_insert, mem_singleton,
    Function.Embedding.coe_prodMap]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl | rfl⟩
    · exact ⟨b.1, ⟨b, hb, .inl rfl⟩, rfl⟩
    · exact ⟨b.1 + Pi.single b.2 1, ⟨b, hb, .inr rfl⟩, (add_assoc _ _ _).symm⟩
  · rintro ⟨y, ⟨b, hb, rfl | rfl⟩, rfl⟩
    · exact ⟨_, ⟨b, hb, rfl⟩, .inl rfl⟩
    · exact ⟨_, ⟨b, hb, rfl⟩, .inr (add_assoc _ _ _).symm⟩

private lemma conn_map (v : ι → ℤ) {C : Finset ((ι → ℤ) × ι)}
    (hC : ∀ A B : Finset ((ι → ℤ) × ι), C = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅) :
    ∀ A B : Finset ((ι → ℤ) × ι), C.map τ[v] = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅ := by
  intro A B hAB hd
  have hback (D : Finset ((ι → ℤ) × ι)) : (D.map τ[-v]).map τ[v] = D := by
    rw [map_map]
    convert D.map_refl
    ext b <;> simp
  obtain ⟨A', hA', rfl⟩ := subset_map_iff.1 (hAB ▸ subset_union_left : A ⊆ C.map τ[v])
  obtain ⟨B', hB', rfl⟩ := subset_map_iff.1 (hAB ▸ subset_union_right : B ⊆ C.map τ[v])
  rw [← map_union, map_inj] at hAB
  rw [sites_map, sites_map, disjoint_image (add_right_injective v)] at hd
  simpa only [map_eq_empty] using hC A' B' hAB hd

/-- A connected set of bonds is not wider in a direction than its number of bonds of that
direction. -/
private lemma sub_le_card_filter_of_conn {C : Finset ((ι → ℤ) × ι)}
    (hC : ∀ A B : Finset ((ι → ℤ) × ι), C = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅)
    {x y : ι → ℤ}
    (hx : x ∈ V[C]) (hy : y ∈ V[C]) (i : ι) :
    y i - x i ≤ #(C.filter (·.2 = i)) := by
  by_contra h
  obtain ⟨a, ha, haC⟩ : ∃ a ∈ Ico (x i) (y i), a ∉ (C.filter (·.2 = i)).image (·.1 i) := by
    refine not_subset.1 fun hsub ↦ ?_
    have := (card_le_card hsub).trans card_image_le
    rw [Int.card_Ico] at this
    lia
  rw [mem_Ico] at ha
  have hne (b) (hb : b ∈ C) (hbi : b.2 = i) : b.1 i ≠ a := fun h ↦
    haC (mem_image.2 ⟨b, mem_filter.2 ⟨hb, hbi⟩, h⟩)
  -- A site of a bond has its `i`-th coordinate on the side of `a` of the base of the bond.
  have hside (b) (hb : b ∈ C) (z) (hz : z ∈ ({b.1, b.1 + Pi.single b.2 1} : Finset (ι → ℤ))) :
      z i ≤ a ↔ b.1 i ≤ a := by
    rcases mem_insert.1 hz with rfl | hz
    · rfl
    rw [mem_singleton.1 hz, Pi.add_apply, Pi.single_apply]
    split_ifs with hbi
    · have := hne b hb hbi.symm
      lia
    · rw [add_zero]
  have hsplit := hC (C.filter fun b ↦ b.1 i ≤ a) (C.filter fun b ↦ ¬ b.1 i ≤ a)
    (filter_union_filter_not_eq _ _).symm (disjoint_left.2 fun z hz hz' ↦ by
      obtain ⟨b, hb, hzb⟩ := mem_biUnion.1 hz
      obtain ⟨b', hb', hzb'⟩ := mem_biUnion.1 hz'
      rw [mem_filter] at hb hb'
      exact hb'.2 ((hside b' hb'.1 z hzb').1 ((hside b hb.1 z hzb).2 hb.2)))
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
  obtain ⟨b', hb', hyb⟩ := mem_biUnion.1 hy
  rcases hsplit with h0 | h0
  · exact (h0 ▸ notMem_empty b) (mem_filter.2 ⟨hb, (hside b hb x hxb).1 ha.1⟩)
  · refine (h0 ▸ notMem_empty b') (mem_filter.2 ⟨hb', fun h' ↦ ?_⟩)
    have := (hside b' hb' y hyb).2 h'
    lia

/-- A connected set of bonds is not wider than its number of bonds. -/
private lemma sub_le_card_of_conn {C : Finset ((ι → ℤ) × ι)}
    (hC : ∀ A B : Finset ((ι → ℤ) × ι), C = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅)
    {x y : ι → ℤ} (hx : x ∈ V[C]) (hy : y ∈ V[C]) (i : ι) : y i - x i ≤ #C :=
  (sub_le_card_filter_of_conn hC hx hy i).trans (by exact_mod_cast card_filter_le _ _)

private lemma subset_box_iff (m : ι → ℤ) (C : Finset ((ι → ℤ) × ι)) :
    C ⊆ B[m] ↔ V[C] ⊆ Fintype.piFinset fun i ↦ Ico 0 (m i) := by
  refine ⟨fun h x hx ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
    obtain ⟨hb1, hb2⟩ := mem_filter.1 (h hb)
    rcases mem_insert.1 hxb with rfl | hxb
    exacts [(mem_product.1 hb1).1, mem_singleton.1 hxb ▸ hb2]
  · have hsub := (subset_biUnion_of_mem (fun b : (ι → ℤ) × ι ↦
      ({b.1, b.1 + Pi.single b.2 1} : Finset (ι → ℤ))) hb).trans h
    exact mem_filter.2 ⟨mem_product.2 ⟨hsub (mem_insert_self _ _), mem_univ _⟩,
      hsub (mem_insert_of_mem (mem_singleton_self _))⟩

private lemma sites_nonempty {C : Finset ((ι → ℤ) × ι)} (hC : C.Nonempty) : V[C].Nonempty :=
  hC.biUnion fun _ _ ↦ insert_nonempty _ _

/-- Two sets of bonds with smallest coordinates zero and a common translate are placed at the same
point. -/
private lemma eq_of_map_eq_map {s s' : Finset ((ι → ℤ) × ι)}
    (hs : ∀ x ∈ V[s], ∀ i, 0 ≤ x i) (hs' : ∀ x ∈ V[s'], ∀ i, 0 ≤ x i)
    (h0 : ∀ i, ∃ x ∈ V[s], x i = 0) (h0' : ∀ i, ∃ x ∈ V[s'], x i = 0) {v v' : ι → ℤ}
    (h : s.map τ[v] = s'.map τ[v']) : s = s' ∧ v = v' := by
  have hle {s s' : Finset ((ι → ℤ) × ι)} (hs' : ∀ x ∈ V[s'], ∀ i, 0 ≤ x i)
      (h0 : ∀ i, ∃ x ∈ V[s], x i = 0) {v v' : ι → ℤ} (h : s.map τ[v] = s'.map τ[v']) (i : ι) :
      v' i ≤ v i := by
    obtain ⟨x, hx, hxi⟩ := h0 i
    have hm : v + x ∈ V[s'.map τ[v']] := by
      rw [← h, sites_map]
      exact mem_image_of_mem _ hx
    rw [sites_map] at hm
    obtain ⟨y, hy, hxy⟩ := mem_image.1 hm
    have h1 := hs' y hy i
    have h2 := congrFun hxy i
    simp only [Pi.add_apply] at h2
    lia
  obtain rfl : v = v' :=
    funext fun i ↦ le_antisymm (hle hs h0' h.symm i) (hle hs' h0 h i)
  exact ⟨map_injective _ h, rfl⟩

/-- A connected set of bonds is a translate of one with all smallest coordinates zero, whose
coordinates are at most its number of bonds. -/
private lemma exists_map_eq_of_conn {C : Finset ((ι → ℤ) × ι)} (hne : C.Nonempty)
    (hc : ∀ A B : Finset ((ι → ℤ) × ι), C = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅) :
    ∃ (s : Finset ((ι → ℤ) × ι)) (v : ι → ℤ), s.map τ[v] = C ∧
      (∀ x ∈ V[s], ∀ i, 0 ≤ x i ∧ x i ≤ #C) ∧ (∀ i, ∃ x ∈ V[s], x i = 0) ∧
      ∀ A B : Finset ((ι → ℤ) × ι), s = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅ := by
  obtain ⟨W, hW⟩ : ∃ W : Finset (ι → ℤ), W = V[C] := ⟨_, rfl⟩
  have hWne : W.Nonempty := hW ▸ sites_nonempty hne
  set v : ι → ℤ := fun i ↦ W.inf' hWne fun x ↦ x i with hv
  have hback : (C.map τ[-v]).map τ[v] = C := by
    rw [map_map]
    convert C.map_refl
    ext b <;> simp
  refine ⟨C.map τ[-v], v, hback, fun x hx i ↦ ?_, fun i ↦ ?_, conn_map (-v) hc⟩
  · rw [sites_map] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨z, hz, hzi⟩ := exists_mem_eq_inf' hWne fun x ↦ x i
    have h1 : v i ≤ y i := inf'_le (fun x : ι → ℤ ↦ x i) (hW ▸ hy)
    have h2 := sub_le_card_of_conn hc (hW ▸ hz) hy i
    have h3 : v i = z i := hzi
    simp only [Pi.add_apply, Pi.neg_apply]
    lia
  · obtain ⟨z, hz, hzi⟩ := exists_mem_eq_inf' hWne fun x ↦ x i
    refine ⟨-v + z, by rw [sites_map]; exact mem_image_of_mem _ (hW ▸ hz), ?_⟩
    have h3 : v i = z i := hzi
    simp only [Pi.add_apply, Pi.neg_apply]
    lia

/-- There are finitely many connected shapes of at most `k` bonds with smallest coordinates
zero. -/
private lemma exists_finset_shapes (k : ℕ) :
    ∃ P : Finset (Finset ((ι → ℤ) × ι)), ∀ s, s ∈ P ↔ s.Nonempty ∧
      (∀ A B : Finset ((ι → ℤ) × ι), s = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅) ∧
      #s ≤ k ∧ (∀ x ∈ V[s], ∀ i, 0 ≤ x i) ∧ ∀ i, ∃ x ∈ V[s], x i = 0 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ((ι → ℤ) × ι), ∀ b : (ι → ℤ) × ι,
      (∀ i, 0 ≤ b.1 i ∧ b.1 i ≤ k) → b ∈ Q :=
    ⟨(Fintype.piFinset fun _ : ι ↦ Icc (0 : ℤ) k) ×ˢ (univ : Finset ι), fun b hb ↦
      mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 (hb i), mem_univ _⟩⟩
  suffices h : {s : Finset ((ι → ℤ) × ι) | s.Nonempty ∧
      (∀ A B : Finset ((ι → ℤ) × ι), s = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅) ∧
      #s ≤ k ∧ (∀ x ∈ V[s], ∀ i, 0 ≤ x i) ∧ ∀ i, ∃ x ∈ V[s], x i = 0}.Finite from
    ⟨h.toFinset, fun _ ↦ h.mem_toFinset⟩
  refine Q.powerset.finite_toSet.subset fun s ⟨_, hc, hk, hpos, hz⟩ ↦
    mem_coe.2 (mem_powerset.2 fun b hb ↦ ?_)
  have hbV : b.1 ∈ V[s] := mem_biUnion.2 ⟨b, hb, mem_insert_self _ _⟩
  refine hQ b fun i ↦ ⟨hpos _ hbV i, ?_⟩
  obtain ⟨y, hy, hyi⟩ := hz i
  have := sub_le_card_of_conn hc hy hbV i
  lia

variable {σ K : Type*} [CommRing K] [Algebra ℚ K] (w : Finset ((ι → ℤ) × ι) → K) (t : ι → σ)

/-- The logarithm of the partition function of a set of bonds. -/
local notation "L[" C "]" =>
  MvPowerSeries.logOf (∑ S ∈ Finset.powerset C,
    MvPowerSeries.C (w S) * ∏ b ∈ S, MvPowerSeries.X (t (Prod.snd b)))

/-- The Möbius transform of the logarithm. -/
local notation "φ[" C "]" => ∑ U ∈ Finset.powerset C, ((-1 : ℤ) ^ Finset.card (C \ U)) • L[U]

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ K] in
private lemma constantCoeff_sum (hw : w ∅ = 1) (C : Finset ((ι → ℤ) × ι)) :
    constantCoeff (∑ S ∈ C.powerset, MvPowerSeries.C (w S) * ∏ b ∈ S, X (t b.2)) = 1 := by
  rw [map_sum, sum_eq_single ∅]
  · simp [hw]
  · intro S _ hS
    obtain ⟨b, hb⟩ := nonempty_of_ne_empty hS
    rw [map_mul, map_prod, prod_eq_zero hb (constantCoeff_X _), mul_zero]
  · simp

/-- A set of bonds does not contribute to a monomial which cannot use all of its bonds. -/
private lemma coeff_moebius_eq_zero_of_forall (hw : w ∅ = 1) {C : Finset ((ι → ℤ) × ι)}
    {d : σ →₀ ℕ} (hd : ∀ x : C →₀ ℕ, x.mapDomain (fun b ↦ t b.val.2) = d → ∃ b, x b = 0) :
    coeff d φ[C] = 0 := by
  set w' : Finset C → K := fun S ↦ w (S.map (.subtype _))
  set L' : Finset C → MvPowerSeries C K :=
    fun U ↦ logOf (∑ S ∈ U.powerset, MvPowerSeries.C (w' S) * ∏ b ∈ S, X b)
  set r : C → σ := fun b ↦ t (Prod.snd b.val)
  have hL (U : Finset C) : L[U.image (·.val)] = rename r (L' U) := by
    have h1 : constantCoeff
        (∑ S ∈ U.powerset, MvPowerSeries.C (w' S) * ∏ b ∈ S, X b) = 1 := by
      rw [map_sum, sum_eq_single ∅]
      · simp [w', hw]
      · intro S _ hS
        obtain ⟨b, hb⟩ := nonempty_of_ne_empty hS
        rw [map_mul, map_prod, prod_eq_zero hb (constantCoeff_X _), mul_zero]
      · simp
    simp only [L']
    rw [rename_eq_subst, ← logOf_subst (.X_comp _) h1, ← rename_eq_subst, map_sum, powerset_image,
      sum_image (image_injective Subtype.val_injective).injOn]
    refine congrArg logOf (sum_congr rfl fun S _ ↦ ?_)
    rw [map_mul, rename_C, map_prod, prod_image Subtype.val_injective.injOn]
    simp only [rename_X, w', map_eq_image, r]
    rfl
  have h := moebius_image (U := C.attach) (φ := Subtype.val) Subtype.val_injective.injOn
    (f := fun U ↦ rename r (L' U)) (f' := fun U ↦ L[U]) fun U _ ↦ hL U
  rw [attach_image_val] at h
  simp only [h, ← map_zsmul, ← map_sum]
  rw [coeff_rename]
  refine sum_eq_zero fun x hx ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hx
  obtain ⟨b, hb⟩ := hd x hx
  exact coeff_moebius_logOf_sum_prod_X_eq_zero (w := w') (by simp [w', hw]) (mem_attach C b) hb

/-- A set of more bonds than the degree does not contribute. -/
private lemma coeff_moebius_eq_zero_of_degree_lt (hw : w ∅ = 1)
    {C : Finset ((ι → ℤ) × ι)} {d : σ →₀ ℕ} (hd : d.degree < #C) : coeff d φ[C] = 0 := by
  refine coeff_moebius_eq_zero_of_forall w t hw fun x hx ↦ ?_
  by_contra! hb
  have hsupp : x.support = univ := eq_univ_of_forall fun b ↦ Finsupp.mem_support_iff.2 (hb b)
  have : Fintype.card C ≤ x.degree := by
    rw [Finsupp.degree_apply, hsupp, Fintype.card_eq_sum_ones]
    exact sum_le_sum fun b _ ↦ Nat.one_le_iff_ne_zero.2 (hb b)
  rw [Fintype.card_coe, ← Finsupp.degree_mapDomain fun b : C ↦ t b.val.2, hx] at this
  lia

/-- A set with more bonds of one direction than the exponent of its variable does not
contribute. -/
private lemma coeff_moebius_eq_zero_of_apply_lt (hw : w ∅ = 1) {C : Finset ((ι → ℤ) × ι)}
    {d : σ →₀ ℕ} {i : ι} (hd : d (t i) < #(C.filter (·.2 = i))) : coeff d φ[C] = 0 := by
  classical
  refine coeff_moebius_eq_zero_of_forall w t hw fun x hx ↦ ?_
  by_contra! hb
  have hcard : #(C.attach.filter fun b ↦ b.val.2 = i) = #(C.filter (·.2 = i)) := by
    rw [filter_attach (fun b : (ι → ℤ) × ι ↦ b.2 = i), card_map, card_attach]
  have hsum : d (t i) = ∑ b : C, if t i = t b.val.2 then x b else 0 := by
    rw [← hx, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), _root_.sum_apply]
    exact sum_congr rfl fun b _ ↦ Finsupp.single_apply
  have : #(C.attach.filter fun b ↦ b.val.2 = i) ≤ d (t i) := by
    rw [hsum, card_filter, univ_eq_attach]
    refine sum_le_sum fun b _ ↦ ?_
    by_cases h : b.val.2 = i
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
      exact Nat.one_le_iff_ne_zero.2 (hb b)
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  omega

/-- A set of bonds which splits does not contribute. -/
private lemma moebius_eq_zero_of_not_conn (hw : w ∅ = 1)
    (hfac : ∀ A B, Disjoint V[A] V[B] → w (A ∪ B) = w A * w B)
    {C : Finset ((ι → ℤ) × ι)}
    (hC : ¬ ∀ A B : Finset ((ι → ℤ) × ι), C = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅) :
    φ[C] = 0 := by
  push Not at hC
  obtain ⟨A, B, rfl, hd, hA, hB⟩ := hC
  have hsites {S A : Finset ((ι → ℤ) × ι)} (h : S ⊆ A) : V[S] ⊆ V[A] :=
    biUnion_subset_biUnion_of_subset_left _ h
  have hdisj : Disjoint A B := disjoint_left.2 fun b hbA hbB ↦
    disjoint_left.1 hd (mem_biUnion.2 ⟨b, hbA, mem_insert_self _ _⟩)
      (mem_biUnion.2 ⟨b, hbB, mem_insert_self _ _⟩)
  refine moebius_eq_zero_of_union hdisj hA hB fun S hS T hT ↦ ?_
  rw [← logOf_mul (constantCoeff_sum w t hw S) (constantCoeff_sum w t hw T),
    sum_powerset_union_eq_mul (hdisj.mono hS hT) fun S' hS' T' hT' ↦ ?_]
  rw [hfac S' T' (hd.mono (hsites (hS'.trans hS)) (hsites (hT'.trans hT))),
    prod_union (hdisj.mono (hS'.trans hS) (hT'.trans hT)), map_mul, mul_mul_mul_comm]

/-- The Möbius transform is translation invariant. -/
private lemma moebius_map (hshift : ∀ v A, w (A.map τ[v]) = w A) (v : ι → ℤ)
    (C : Finset ((ι → ℤ) × ι)) : φ[C.map τ[v]] = φ[C] := by
  rw [map_eq_image]
  refine moebius_image (τ[v]).injective.injOn (f := fun U ↦ L[U]) fun U _ ↦ ?_
  rw [powerset_image, sum_image (image_injective (τ[v]).injective).injOn]
  refine congrArg logOf (sum_congr rfl fun S _ ↦ ?_)
  rw [← map_eq_image, hshift, prod_map]
  simp

/-- The logarithm of the partition function of a box is the sum over the placements in the box of
the connected shapes of at most as many bonds as the degree. -/
private lemma coeff_logOf_box_eq_sum (hw : w ∅ = 1)
    (hfac : ∀ A B, Disjoint V[A] V[B] → w (A ∪ B) = w A * w B)
    (hshift : ∀ v A, w (A.map τ[v]) = w A) (d : σ →₀ ℕ) (P : Finset (Finset ((ι → ℤ) × ι)))
    (hP : ∀ s, s ∈ P ↔ s.Nonempty ∧
      (∀ A B : Finset ((ι → ℤ) × ι), s = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅) ∧
      #s ≤ d.degree ∧ (∀ x ∈ V[s], ∀ i, 0 ≤ x i) ∧ ∀ i, ∃ x ∈ V[s], x i = 0)
    (W : P → Finset (ι → ℤ)) (hW : ∀ s, W s = V[s.val]) (hne : ∀ s, (W s).Nonempty)
    (m : ι → ℤ) :
    coeff d L[B[m]] = ∑ s : P, ∑ _v ∈ (Fintype.piFinset fun i ↦
      Ico (-(W s).inf' (hne s) fun x ↦ x i) (m i - (W s).sup' (hne s) fun x ↦ x i)),
        coeff d φ[s.val] := by
  classical
  set G := (B[m]).powerset.filter fun C ↦ C.Nonempty ∧
    (∀ A B : Finset ((ι → ℤ) × ι), C = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅) ∧
    #C ≤ d.degree with hG
  have hG0 : coeff d L[B[m]] = ∑ C ∈ G, coeff d φ[C] := by
    have hM := eq_sum_moebius (fun W ↦ L[W]) B[m]
    rw [hM, map_sum]
    refine (sum_subset (filter_subset _ _) fun C hC hC' ↦ ?_).symm
    rcases C.eq_empty_or_nonempty with rfl | h0
    · simp [hw, logOf_one]
    by_cases hc : ∀ A B : Finset ((ι → ℤ) × ι),
        C = A ∪ B → Disjoint V[A] V[B] → A = ∅ ∨ B = ∅
    · exact coeff_moebius_eq_zero_of_degree_lt w t hw
        (not_le.1 fun hk ↦ hC' (mem_filter.2 ⟨hC, h0, hc, hk⟩))
    · rw [moebius_eq_zero_of_not_conn w t hw hfac hc, map_zero]
  rw [hG0, sum_sigma']
  refine (sum_bij (fun p _ ↦ p.1.val.map τ[p.2]) (fun p hp ↦ ?_) (fun p _ q _ h ↦ ?_)
    (fun C hC ↦ ?_) fun p _ ↦ ?_).symm
  · obtain ⟨-, hv⟩ := mem_sigma.1 hp
    obtain ⟨h0, hc, hk, -⟩ := (hP _).1 p.1.property
    refine mem_filter.2 ⟨mem_powerset.2 ((subset_box_iff _ _).2 ?_), h0.map, conn_map _ hc,
      (card_map _).trans_le hk⟩
    rw [sites_map, ← hW]
    exact (image_add_subset_box_iff (hne p.1) m p.2).2 hv
  · obtain ⟨⟨s, hs⟩, v⟩ := p
    obtain ⟨⟨s', hs'⟩, v'⟩ := q
    obtain ⟨-, -, -, hpos, hz⟩ := (hP _).1 hs
    obtain ⟨-, -, -, hpos', hz'⟩ := (hP _).1 hs'
    obtain ⟨rfl, rfl⟩ := eq_of_map_eq_map hpos hpos' hz hz' h
    rfl
  · obtain ⟨hCB, h0, hc, hk⟩ := mem_filter.1 hC
    obtain ⟨s, v, hv, hb, hz, hcs⟩ := exists_map_eq_of_conn h0 hc
    have hsC : #s = #C := by rw [← hv, card_map]
    have hs : s ∈ P := (hP _).2 ⟨card_pos.1 (hsC ▸ card_pos.2 h0), hcs, hsC ▸ hk,
      fun x hx i ↦ (hb x hx i).1, hz⟩
    refine ⟨⟨⟨s, hs⟩, v⟩, mem_sigma.2 ⟨mem_univ _, ?_⟩, hv⟩
    refine (image_add_subset_box_iff (hne ⟨s, hs⟩) m v).1 ?_
    rw [hW, ← sites_map, hv]
    exact (subset_box_iff _ _).1 (mem_powerset.1 hCB)
  · exact congrArg (coeff d) (moebius_map w t hshift _ _).symm

/-- **The alternating sum over the boxes does not depend on the box.** For a translation invariant
weight which factorizes over sets of bonds with no site in common, the coefficient at `d` of the
alternating sum of the logarithms of the partition functions of the boxes of sides `n i` and
`n i - 1` is the same for all `n` whose side `n i` is larger than the exponent in `d` of the
variable of direction `i`. This is how the bulk coefficients are obtained from finite boxes (Li, Li,
Qi and Sun, Lemma A.2, there with sides larger than the degree). -/
theorem exists_sum_neg_one_pow_card_mul_coeff_logOf_box (hw : w ∅ = 1)
    (hfac : ∀ A B, Disjoint V[A] V[B] → w (A ∪ B) = w A * w B)
    (hshift : ∀ v A, w (A.map τ[v]) = w A) (d : σ →₀ ℕ) :
    ∃ c : K, ∀ n : ι → ℤ, (∀ i, (d (t i) : ℤ) < n i) →
      ∑ T : Finset ι, (-1) ^ #T * coeff d L[B[fun i ↦ n i - if i ∈ T then 1 else 0]] = c := by
  classical
  obtain ⟨P, hP⟩ := exists_finset_shapes (ι := ι) d.degree
  obtain ⟨W, hW⟩ : ∃ W : P → Finset (ι → ℤ), ∀ s, W s = V[s.val] := ⟨_, fun _ ↦ rfl⟩
  have hne (s : P) : (W s).Nonempty := hW s ▸ sites_nonempty ((hP _).1 s.property).1
  refine ⟨∑ s : P, coeff d φ[s.val], fun n hn ↦ ?_⟩
  -- Every shape is counted once by the alternating sum.
  have hcount (s : P) (hs : ∀ i, #(s.val.filter (·.2 = i)) ≤ d (t i)) :
      ∑ T : Finset ι, (-1 : K) ^ #T *
      #(Fintype.piFinset fun i ↦ Ico (-(W s).inf' (hne s) fun x ↦ x i)
        (n i - (if i ∈ T then 1 else 0) - (W s).sup' (hne s) fun x ↦ x i)) = 1 := by
    obtain ⟨-, hc, hk, hpos, hz⟩ := (hP _).1 s.property
    have h := sum_neg_one_pow_card_mul_card_translates (hne s) n fun i ↦ by
      obtain ⟨y, hy, hyi⟩ := hz i
      have hmem (x) : x ∈ W s ↔ x ∈ V[s.val] := by rw [hW]
      have h1 : (W s).sup' (hne s) (fun x ↦ x i) ≤ d (t i) :=
        sup'_le _ _ fun x hx' ↦ by
          have hx := (hmem x).1 hx'
          have := sub_le_card_filter_of_conn hc hy hx i
          have := hs i
          lia
      have h2 : (W s).inf' (hne s) (fun x ↦ x i) = 0 :=
        le_antisymm ((inf'_le _ ((hmem y).2 hy)).trans_eq hyi)
          (le_inf' _ _ fun z hz ↦ hpos z ((hmem z).1 hz) i)
      have h3 := hn i
      lia
    exact_mod_cast congrArg (Int.cast : ℤ → K) h
  simp only [coeff_logOf_box_eq_sum w t hw hfac hshift d P hP W hW hne, sum_const, nsmul_eq_mul,
    mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_mul]
  by_cases hs : ∀ i, #(s.val.filter (·.2 = i)) ≤ d (t i)
  · rw [hcount s hs, one_mul]
  obtain ⟨i, hi⟩ := not_forall.1 hs
  rw [coeff_moebius_eq_zero_of_apply_lt w t hw (not_le.1 hi), mul_zero]

end Finset
