/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SetFamily.SimplicialOrder

/-!
# Harper's vertex isoperimetric theorem

Among the families of subsets of a finite set with a given number of members, the initial segments
of the simplicial order have the smallest Hamming neighbourhoods, and the smallest vertex
boundaries. The theorem holds for families of every size. For the size of a ball it is also a case
of the weighted inequality in `WeightedVertexIsoperimetry.lean`, which has no optimal value for the
other sizes.

The proof is by compression. Replacing the two halves of a family, with and without a given element,
by initial segments of the same sizes does not enlarge the neighbourhood. A family that does not
change under any of these steps is an initial segment, or it differs from one by the exchange of a
set and its complement.

## Main results

* `Finset.card_filter_symmDiff_le_one_le_of_initSeg`: the isoperimetric theorem.
* `Finset.card_filter_symmDiff_le_le_of_initSeg`: the theorem for the sets at distance at most `r`.
* `Finset.card_filter_symmDiff_eq_one_le_of_initSeg`: the theorem for the vertex boundary.
* `Finset.card_filter_symmDiff_eq_one_eq_of_fin_two`: the minimal families are not unique.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combinatorial Theory
  **1** (1966), 385–393.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 7.6 and Exercises 7.11–7.13.
-/

public section

open scoped symmDiff

namespace Finset

variable {ι : Type*} [LinearOrder ι] {s : Finset ι}

/-- **One compression step** (Boucheron, Lugosi and Massart, Exercise 7.11). If both halves of a
family are replaced by initial segments of the same sizes, then the neighbourhood does not grow. -/
private theorem card_filter_symmDiff_le_one_le_of_subfamily {i : ι} (hi : i ∉ s)
    {ℬ 𝒞 : Finset (Finset ι)} (hℬ : ℬ ⊆ (insert i s).powerset) (h𝒞 : 𝒞 ⊆ (insert i s).powerset)
    (ih : ∀ 𝒜 ⊆ s.powerset, ∀ 𝒮 ⊆ s.powerset, #𝒮 = #𝒜 →
      (∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮) →
      #{t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} ≤ #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1})
    (h0 : ∀ t ∈ 𝒞.nonMemberSubfamily i, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t →
      u ∈ 𝒞.nonMemberSubfamily i)
    (h1 : ∀ t ∈ 𝒞.memberSubfamily i, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t →
      u ∈ 𝒞.memberSubfamily i)
    (hc0 : #(𝒞.nonMemberSubfamily i) = #(ℬ.nonMemberSubfamily i))
    (hc1 : #(𝒞.memberSubfamily i) = #(ℬ.memberSubfamily i)) :
    #{t ∈ (insert i s).powerset | ∃ u ∈ 𝒞, #(t ∆ u) ≤ 1} ≤
      #{t ∈ (insert i s).powerset | ∃ u ∈ ℬ, #(t ∆ u) ≤ 1} := by
  have hI := nonMemberSubfamily_subset_powerset h𝒞
  have hJ := memberSubfamily_subset_powerset h𝒞
  have hB0 := nonMemberSubfamily_subset_powerset hℬ
  have hB1 := memberSubfamily_subset_powerset hℬ
  -- of two initial segments one contains the other, so their union has the size of the larger one
  have key {𝒮 𝒯 𝒜 𝒜' : Finset (Finset ι)} (h𝒮 : 𝒮 ⊆ s.powerset) (h𝒯 : 𝒯 ⊆ s.powerset)
      (h𝒜 : 𝒜 ⊆ s.powerset)
      (h𝒮' : ∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮)
      (h𝒯' : ∀ t ∈ 𝒯, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒯)
      (hc : #𝒮 = #𝒜) (hc' : #𝒯 = #𝒜') :
      #({t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} ∪ 𝒯) ≤
        #({t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1} ∪ 𝒜') := by
    rcases subset_total_of_initSeg simplicialKey_injective.injOn (filter_subset _ _) h𝒯
      (mem_filter_symmDiff_le_one_of_simplicialKey_lt h𝒮') h𝒯' with h | h
    · rw [union_eq_right.2 h, hc']
      exact card_le_card subset_union_right
    · rw [union_eq_left.2 h]
      exact (ih 𝒜 h𝒜 𝒮 h𝒮 hc h𝒮').trans (card_le_card subset_union_left)
  rw [← card_memberSubfamily_add_card_nonMemberSubfamily i,
    ← card_memberSubfamily_add_card_nonMemberSubfamily i (filter _ _)]
  simp only [nonMemberSubfamily_filter_symmDiff_le_one hi h𝒞,
    nonMemberSubfamily_filter_symmDiff_le_one hi hℬ,
    memberSubfamily_filter_symmDiff_le_one hi h𝒞, memberSubfamily_filter_symmDiff_le_one hi hℬ]
  exact add_le_add (key hJ hI hB1 h1 h0 hc1 hc0) (key hI hJ hB0 h0 h1 hc0 hc1)

/-- **The iteration** (Boucheron, Lugosi and Massart, Exercise 7.12). If a family has the smallest
sum of an increasing function among the families with a neighbourhood which is not larger, then both
halves are initial segments. -/
private theorem initSeg_subfamily_of_minimal {i : ι} (hi : i ∉ s) {ℬ : Finset (Finset ι)}
    (hℬ : ℬ ⊆ (insert i s).powerset)
    (ih : ∀ 𝒜 ⊆ s.powerset, ∀ 𝒮 ⊆ s.powerset, #𝒮 = #𝒜 →
      (∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮) →
      #{t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} ≤ #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1})
    {g : Finset ι → ℕ} (hg : ∀ t ∈ (insert i s).powerset, ∀ u ∈ (insert i s).powerset,
      simplicialKey u < simplicialKey t → g u < g t)
    (hmin : ∀ 𝒞 ⊆ (insert i s).powerset, #𝒞 = #ℬ →
      #{t ∈ (insert i s).powerset | ∃ u ∈ 𝒞, #(t ∆ u) ≤ 1} ≤
        #{t ∈ (insert i s).powerset | ∃ u ∈ ℬ, #(t ∆ u) ≤ 1} → ∑ t ∈ ℬ, g t ≤ ∑ t ∈ 𝒞, g t) :
    (∀ t ∈ ℬ.nonMemberSubfamily i, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t →
      u ∈ ℬ.nonMemberSubfamily i) ∧
    ∀ t ∈ ℬ.memberSubfamily i, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t →
      u ∈ ℬ.memberSubfamily i := by
  have hinj {P : Finset (Finset ι)} : Set.InjOn (simplicialKey (ι := ι)) P :=
    simplicialKey_injective.injOn
  have h0 := nonMemberSubfamily_subset_powerset hℬ
  have h1 := memberSubfamily_subset_powerset hℬ
  have hns {t : Finset ι} (ht : t ∈ s.powerset) : i ∉ t := fun h ↦ hi (mem_powerset.1 ht h)
  have hsP {t : Finset ι} (ht : t ∈ s.powerset) : t ∈ (insert i s).powerset :=
    mem_powerset.2 ((mem_powerset.1 ht).trans (subset_insert i s))
  have hiP {t : Finset ι} (ht : t ∈ s.powerset) : insert i t ∈ (insert i s).powerset :=
    mem_powerset.2 (insert_subset_insert i (mem_powerset.1 ht))
  obtain ⟨I, hI, hIc, hI'⟩ := exists_initSeg_card_eq simplicialKey (card_le_card h0)
  obtain ⟨J, hJ, hJc, hJ'⟩ := exists_initSeg_card_eq simplicialKey (card_le_card h1)
  obtain ⟨𝒞, h𝒞, rfl, rfl⟩ := exists_nonMemberSubfamily_eq_memberSubfamily_eq hi hI hJ
  have hle := hmin 𝒞 h𝒞 (by
    rw [← card_memberSubfamily_add_card_nonMemberSubfamily i, hIc, hJc,
      card_memberSubfamily_add_card_nonMemberSubfamily])
    (card_filter_symmDiff_le_one_le_of_subfamily hi hℬ h𝒞 ih hI' hJ' hIc hJc)
  rw [sum_eq_sum_subfamily i, sum_eq_sum_subfamily i 𝒞] at hle
  have hg0 : ∀ t ∈ s.powerset, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → g u < g t :=
    fun t ht u hu h ↦ hg t (hsP ht) u (hsP hu) h
  have hg1 : ∀ t ∈ s.powerset, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t →
      g (insert i u) < g (insert i t) := fun t ht u hu h ↦
    hg _ (hiP ht) _ (hiP hu) ((simplicialKey_insert_lt_insert (hns hu) (hns ht)).2 h)
  have key0 := sum_lt_sum_of_initSeg hinj hg0 hI h0 hI' hIc
  have key1 := sum_lt_sum_of_initSeg hinj hg1 hJ h1 hJ' hJc
  have e0 : 𝒞.nonMemberSubfamily i = ℬ.nonMemberSubfamily i := by
    by_contra h
    have h2 := key0 h
    rcases eq_or_ne (𝒞.memberSubfamily i) (ℬ.memberSubfamily i) with h' | h'
    · rw [h'] at hle
      omega
    · have := key1 h'
      omega
  have e1 : 𝒞.memberSubfamily i = ℬ.memberSubfamily i := by
    by_contra h
    have h2 := key1 h
    rw [e0] at hle
    omega
  exact ⟨e0 ▸ hI', e1 ▸ hJ'⟩

/-- If a family contains all sets before `x`, and `x` contains the smallest element of `s`, then the
neighbours of `x` are neighbours of the family. -/
private theorem filter_symmDiff_le_one_insert_erase_subset (hs : s.Nonempty) {x : Finset ι}
    (hx : x ∈ s.powerset) (hm : s.min' hs ∈ x) {𝒜 ℬ : Finset (Finset ι)}
    (h𝒜 : ∀ {z}, z ∈ s.powerset → simplicialKey z < simplicialKey x → z ∈ 𝒜) (h𝒜ℬ : 𝒜 ⊆ ℬ) :
    ({t ∈ s.powerset | ∃ u ∈ insert x 𝒜, #(t ∆ u) ≤ 1} : Finset (Finset ι)) ⊆
      {t ∈ s.powerset | ∃ u ∈ ℬ, #(t ∆ u) ≤ 1} := by
  intro t ht
  obtain ⟨hts, u, hu, htu⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨hts, ?_⟩
  rcases mem_insert.1 hu with rfl | hu
  swap
  · exact ⟨u, h𝒜ℬ hu, htu⟩
  have herase {a : ι} (ha : a ∈ u) : u.erase a ∈ ℬ :=
    h𝒜ℬ (h𝒜 (mem_powerset.2 ((erase_subset a u).trans (mem_powerset.1 hx)))
      (simplicialKey_lt_of_card_lt (card_erase_lt_of_mem ha)))
  rcases eq_or_insert_or_erase_of_card_symmDiff_le_one htu with rfl | ⟨j, hj, rfl⟩ | ⟨a, ha, rfl⟩
  · exact ⟨_, herase hm, card_erase_symmDiff_le_one t _⟩
  · have hjs : j ∈ s := mem_powerset.1 hts (mem_insert_self j u)
    have hjm : s.min' hs ≠ j := fun h ↦ hj (h ▸ hm)
    refine ⟨(insert j u).erase (s.min' hs), h𝒜ℬ (h𝒜 (mem_powerset.2
      ((erase_subset _ _).trans (mem_powerset.1 hts))) (simplicialKey_lt_iff.2 (.inr ⟨?_, ?_⟩))),
      card_erase_symmDiff_le_one _ _⟩
    · rw [card_erase_of_mem (mem_insert_of_mem hm), card_insert_of_notMem hj, Nat.add_sub_cancel]
    · refine Colex.toColex_lt_toColex_iff_exists_forall_lt.2
        ⟨j, mem_erase.2 ⟨hjm.symm, mem_insert_self j u⟩, hj, fun b hb hb' ↦ ?_⟩
      have : b = s.min' hs := by
        by_contra h
        exact hb' (mem_erase.2 ⟨h, mem_insert_of_mem hb⟩)
      exact this ▸ (min'_le s j hjs).lt_of_ne hjm
  · exact ⟨_, herase ha, by simp⟩

/-- If `y` is the set after its complement `x`, and `x` does not contain the smallest element of
`s`, then `y` contains only this element. -/
private theorem eq_singleton_min'_of_forall_le (hs : s.Nonempty) {x y : Finset ι}
    (hxy : x = s \ y) (hm : s.min' hs ∉ x) (hlt : simplicialKey x < simplicialKey y)
    (hle : ∀ z ∈ s.powerset, simplicialKey x < simplicialKey z →
      simplicialKey y ≤ simplicialKey z) : y = {s.min' hs} := by
  have hms := min'_mem s hs
  have hmy : s.min' hs ∈ y := by
    by_contra h
    exact hm (hxy ▸ mem_sdiff.2 ⟨hms, h⟩)
  have hdisj {b : ι} (hb : b ∈ x) : b ∉ y := (mem_sdiff.1 (hxy ▸ hb)).2
  have hcard : #y ≤ 1 → y = {s.min' hs} := fun h ↦
    (eq_of_subset_of_card_le (singleton_subset_iff.2 hmy) (by rwa [card_singleton])).symm
  rcases x.eq_empty_or_nonempty with rfl | hx0
  · refine hcard ((card_le_of_simplicialKey_le (hle _ (mem_powerset.2
      (singleton_subset_iff.2 hms)) (simplicialKey_lt_of_card_lt ?_))).trans_eq (card_singleton _))
    simp
  have hxs : x ⊆ s := hxy ▸ sdiff_subset
  set a := x.min' hx0
  have ha : a ∈ x := min'_mem x hx0
  have hma : s.min' hs ≠ a := fun h ↦ hm (h ▸ ha)
  have hmw : s.min' hs ∉ x.erase a := fun h ↦ hm (mem_of_mem_erase h)
  have hcw : #(insert (s.min' hs) (x.erase a)) = #x := by
    rw [card_insert_of_notMem hmw, card_erase_add_one ha]
  have haw : a ∉ insert (s.min' hs) (x.erase a) := by simp [hma.symm]
  have hw := hle (insert (s.min' hs) (x.erase a))
    (mem_powerset.2 (insert_subset hms ((erase_subset _ _).trans hxs)))
    (simplicialKey_lt_iff.2 (.inr ⟨hcw.symm, Colex.toColex_lt_toColex_iff_exists_forall_lt.2
      ⟨a, ha, haw, fun b hb hb' ↦ ?_⟩⟩))
  swap
  · rcases mem_insert.1 hb with rfl | hb
    · exact (min'_le s a (hxs ha)).lt_of_ne hma
    · exact absurd (mem_of_mem_erase hb) hb'
  have hcyx : #y = #x := le_antisymm ((card_le_of_simplicialKey_le hw).trans_eq hcw)
    (card_le_of_simplicialKey_le hlt.le)
  refine hcard (hcyx.trans_le (card_le_one.2 fun e he e' he' ↦ ?_))
  suffices h : ∀ e ∈ x, e = a from (h e he).trans (h e' he').symm
  intro e he
  by_contra hea
  have hae : a < e := (min'_le x e he).lt_of_ne (Ne.symm hea)
  have hew : e ∈ insert (s.min' hs) (x.erase a) := mem_insert_of_mem (mem_erase.2 ⟨hea, he⟩)
  obtain ⟨c, hc, -, hc'⟩ := Colex.toColex_lt_toColex_iff_exists_forall_lt.1
    ((simplicialKey_lt_iff.1 hlt).resolve_left hcyx.not_gt).2
  rcases hw.eq_or_lt with hw | hw
  · exact hdisj he (simplicialKey_injective hw ▸ hew)
  obtain ⟨d, hd, -, hd'⟩ := Colex.toColex_lt_toColex_iff_exists_forall_lt.1
    ((simplicialKey_lt_iff.1 hw).resolve_left (by rw [hcw, hcyx]; exact lt_irrefl _)).2
  have hdc : d < c := hc' d hd fun h ↦ hdisj h hd
  have hca : c ≠ a := (hae.trans ((hd' e hew (hdisj he)).trans hdc)).ne'
  exact hdc.not_gt (hd' c (mem_insert_of_mem (mem_erase.2 ⟨hca, hc⟩)) (hdisj hc))

/-- If a family contains a singleton `y`, and `s` has at most one other element, then all subsets of
`s` are neighbours of the family. If there is another element, then the family must also contain the
empty set. -/
private theorem powerset_subset_filter_symmDiff_le_one {ℬ : Finset (Finset ι)} {y : Finset ι}
    (hys : y ⊆ s) (hy : y ∈ ℬ) (hy1 : #y = 1) (h0 : (s \ y).Nonempty → ∅ ∈ ℬ) (hx1 : #(s \ y) ≤ 1) :
    s.powerset ⊆ {t ∈ s.powerset | ∃ u ∈ ℬ, #(t ∆ u) ≤ 1} := fun t ht ↦ by
  refine mem_filter.2 ⟨ht, ?_⟩
  by_cases hty : #(t ∆ y) ≤ 1
  · exact ⟨y, hy, hty⟩
  have hs2 : #(s \ y) + #y = #s := card_sdiff_add_card_eq_card hys
  have h1 : t ∆ y = s := eq_of_subset_of_card_le
    (symmDiff_subset_union.trans (union_subset (mem_powerset.1 ht) hys)) (by omega)
  have h2 : t = s \ y := by
    rw [← symmDiff_of_ge hys, ← h1, symmDiff_symmDiff_cancel_right]
  rw [h1] at hty
  refine ⟨∅, h0 (card_pos.1 (by omega)), ?_⟩
  rwa [h2, symmDiff_comm, symmDiff_of_le (empty_subset _), sdiff_empty]

/-- **The end of the compression** (Boucheron, Lugosi and Massart, Exercise 7.13). A family with
initial segments as halves for every element is an initial segment, up to the exchange of a set and
its complement. In both cases some initial segment of the same size has a neighbourhood which is not
larger. -/
private theorem exists_initSeg_of_subfamily {ℬ : Finset (Finset ι)} (hℬ : ℬ ⊆ s.powerset)
    (h : ∀ x ∈ s.powerset, x ∉ ℬ → ∀ y ∈ ℬ, simplicialKey x < simplicialKey y → x = s \ y) :
    ∃ 𝒮 ⊆ s.powerset, #𝒮 = #ℬ ∧
      (∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮) ∧
      #{t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} ≤ #{t ∈ s.powerset | ∃ u ∈ ℬ, #(t ∆ u) ≤ 1} := by
  by_cases hinit : ∀ t ∈ ℬ, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ ℬ
  · exact ⟨ℬ, hℬ, rfl, hinit, le_rfl⟩
  push Not at hinit
  obtain ⟨y, hy, x, hxs, hxy, hx⟩ := hinit
  have hyx := h x hxs hx y hy hxy
  have hys := mem_powerset.1 (hℬ hy)
  -- the only pair in the wrong order is `x`, `y`
  have hbelow {z : Finset ι} (hz : z ∈ s.powerset) (hzx : simplicialKey z < simplicialKey x) :
      z ∈ ℬ.erase y := by
    refine mem_erase.2 ⟨fun h' ↦ (h' ▸ hzx).not_gt hxy, ?_⟩
    by_contra h'
    exact hzx.ne (congrArg _ ((h z hz h' y hy (hzx.trans hxy)).trans hyx.symm))
  have habove {t : Finset ι} (ht : t ∈ ℬ) (hxt : simplicialKey x < simplicialKey t) : t = y := by
    have h1 := h x hxs hx t ht hxt
    rw [← sdiff_sdiff_eq_self (mem_powerset.1 (hℬ ht)), ← h1, hyx, sdiff_sdiff_eq_self hys]
  have hbetween {z : Finset ι} (hz : z ∈ s.powerset) (hxz : simplicialKey x < simplicialKey z) :
      simplicialKey y ≤ simplicialKey z := by
    by_contra! hzy
    by_cases hzB : z ∈ ℬ
    · exact hzy.ne (congrArg _ (habove hzB hxz))
    · exact hxz.ne (congrArg _ (hyx.trans (h z hz hzB y hy hzy).symm))
  refine ⟨insert x (ℬ.erase y), insert_subset hxs ((erase_subset _ _).trans hℬ), ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fun h' ↦ hx (mem_of_mem_erase h'), card_erase_add_one hy]
  · intro t ht u hu hut
    refine mem_insert_of_mem (hbelow hu ?_)
    rcases mem_insert.1 ht with rfl | ht
    · exact hut
    · obtain ⟨hty, ht⟩ := mem_erase.1 ht
      refine hut.trans ((lt_or_gt_of_ne fun h' ↦ hx ?_).resolve_right fun h' ↦ hty (habove ht h'))
      exact simplicialKey_injective h' ▸ ht
  · have hs : s.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
      subst h0
      exact hxy.ne (congrArg _ ((subset_empty.1 (mem_powerset.1 hxs)).trans
        (subset_empty.1 hys).symm))
    by_cases hm : s.min' hs ∈ x
    · exact card_le_card (filter_symmDiff_le_one_insert_erase_subset hs hxs hm hbelow
        (erase_subset _ _))
    · have hym := eq_singleton_min'_of_forall_le hs hyx hm hxy fun z hz ↦ hbetween hz
      have hy1 : #y = 1 := by rw [hym, card_singleton]
      refine card_le_card ((filter_subset _ _).trans (powerset_subset_filter_symmDiff_le_one hys hy
        hy1 (fun h0 ↦ mem_of_mem_erase (hbelow (empty_mem_powerset s)
          (simplicialKey_lt_of_card_lt ?_))) ?_))
      · rwa [card_empty, card_pos, hyx]
      · exact hyx ▸ (card_le_of_simplicialKey_le hxy.le).trans_eq hy1

private theorem card_filter_symmDiff_le_one_le_of_card_eq (s : Finset ι) :
    ∀ 𝒜 ⊆ s.powerset, ∀ 𝒮 ⊆ s.powerset, #𝒮 = #𝒜 →
      (∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮) →
      #{t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} ≤
        #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1} := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro 𝒜 h𝒜 𝒮 h𝒮 hcard hS
  -- among the families with a neighbourhood which is not larger, take the first one
  let g : Finset ι → ℕ := fun t ↦ #{u ∈ s.powerset | simplicialKey u < simplicialKey t}
  have hg : ∀ t ∈ s.powerset, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → g u < g t :=
    fun t _ u hu hut ↦ card_lt_card ⟨fun v hv ↦ mem_filter.2 ⟨(mem_filter.1 hv).1,
      (mem_filter.1 hv).2.trans hut⟩, fun h ↦ (mem_filter.1 (h (mem_filter.2 ⟨hu, hut⟩))).2.false⟩
  obtain ⟨ℬ, hℬ, hmin⟩ := exists_min_image {ℬ ∈ s.powerset.powerset | #ℬ = #𝒜 ∧
    #{t ∈ s.powerset | ∃ u ∈ ℬ, #(t ∆ u) ≤ 1} ≤ #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1}}
    (fun ℬ ↦ ∑ t ∈ ℬ, g t) ⟨𝒜, mem_filter.2 ⟨mem_powerset.2 h𝒜, rfl, le_rfl⟩⟩
  obtain ⟨hℬP, hℬc, hℬN⟩ := mem_filter.1 hℬ
  rw [mem_powerset] at hℬP
  have hhalf {i : ι} (hi : i ∈ s) := initSeg_subfamily_of_minimal (notMem_erase i s) (ℬ := ℬ)
    (g := g) (by rwa [insert_erase hi]) (ih _ (erase_ssubset hi)) (by rwa [insert_erase hi]) (by
      rw [insert_erase hi]
      exact fun 𝒞 h𝒞 hc hN ↦ hmin 𝒞 (mem_filter.2
        ⟨mem_powerset.2 h𝒞, hc.trans hℬc, hN.trans hℬN⟩))
  obtain ⟨𝒯, h𝒯, h𝒯c, hT, h𝒯N⟩ := exists_initSeg_of_subfamily hℬP fun x hx hxℬ y hy hxy ↦ by
    have hys := hℬP hy
    rw [mem_powerset] at hx hys
    ext i
    rw [mem_sdiff]
    by_cases hi : i ∈ s
    swap
    · exact ⟨fun h ↦ absurd (hx h) hi, fun h ↦ absurd h.1 hi⟩
    simp only [hi, true_and]
    refine ⟨fun hix hiy ↦ hxℬ ?_, fun hiy ↦ ?_⟩
    · have h := (hhalf hi).2 (y.erase i) (mem_memberSubfamily.2
        ⟨by rwa [insert_erase hiy], notMem_erase i y⟩) (x.erase i)
        (mem_powerset.2 (erase_subset_erase i hx)) (by
          rw [← simplicialKey_insert_lt_insert (notMem_erase i x) (notMem_erase i y),
            insert_erase hix, insert_erase hiy]
          exact hxy)
      rw [mem_memberSubfamily, insert_erase hix] at h
      exact h.1
    · by_contra hix
      exact hxℬ (mem_nonMemberSubfamily.1 ((hhalf hi).1 y (mem_nonMemberSubfamily.2 ⟨hy, hiy⟩) x
        (mem_powerset.2 (subset_erase.2 ⟨hx, hix⟩)) hxy)).1
  have hST : 𝒮 = 𝒯 := by
    have h1 : #𝒯 = #𝒮 := h𝒯c.trans (hℬc.trans hcard.symm)
    rcases subset_total_of_initSeg simplicialKey_injective.injOn h𝒮 h𝒯 hS hT with h | h
    · exact eq_of_subset_of_card_le h h1.le
    · exact (eq_of_subset_of_card_le h h1.ge).symm
  exact hST ▸ h𝒯N.trans hℬN

/-- **Harper's vertex isoperimetric theorem** (Boucheron, Lugosi and Massart, Theorem 7.6). Among
the families of subsets of a finite set with at least as many members, the initial segments of the
simplicial order have the smallest Hamming neighbourhoods. -/
theorem card_filter_symmDiff_le_one_le_of_initSeg {𝒜 𝒮 : Finset (Finset ι)}
    (h𝒜 : 𝒜 ⊆ s.powerset) (h𝒮 : 𝒮 ⊆ s.powerset)
    (hS : ∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮)
    (hcard : #𝒮 ≤ #𝒜) :
    #{t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ 1} ≤ #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1} := by
  obtain ⟨𝒜', h𝒜', hc⟩ := exists_subset_card_eq hcard
  exact (card_filter_symmDiff_le_one_le_of_card_eq s 𝒜' (h𝒜'.trans h𝒜) 𝒮 h𝒮 hc.symm hS).trans
    (card_le_card fun t ht ↦ by
      obtain ⟨hts, u, hu, htu⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨hts, u, h𝒜' hu, htu⟩)

/-- **Harper's theorem for larger distances.** Among the families of subsets of a finite set with at
least as many members, the initial segments of the simplicial order have the smallest number of sets
at distance at most `r`. -/
theorem card_filter_symmDiff_le_le_of_initSeg {𝒜 𝒮 : Finset (Finset ι)}
    (h𝒜 : 𝒜 ⊆ s.powerset) (h𝒮 : 𝒮 ⊆ s.powerset)
    (hS : ∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮)
    (hcard : #𝒮 ≤ #𝒜) (r : ℕ) :
    #{t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ r} ≤ #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ r} := by
  have hzero {ℬ : Finset (Finset ι)} (hℬ : ℬ ⊆ s.powerset) :
      ({t ∈ s.powerset | ∃ u ∈ ℬ, #(t ∆ u) ≤ 0} : Finset (Finset ι)) = ℬ := by
    ext t
    simp only [mem_filter, Nat.le_zero, card_eq_zero]
    exact ⟨fun ⟨_, u, hu, htu⟩ ↦ symmDiff_eq_bot.1 (show t ∆ u = ⊥ from htu) ▸ hu,
      fun ht ↦ ⟨hℬ ht, t, ht, symmDiff_self t⟩⟩
  suffices h : (∀ t ∈ ({t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ r} : Finset (Finset ι)),
      ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t →
        u ∈ ({t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ r} : Finset (Finset ι))) ∧
      #{t ∈ s.powerset | ∃ u ∈ 𝒮, #(t ∆ u) ≤ r} ≤ #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ r} from
    h.2
  induction r with
  | zero =>
    rw [hzero h𝒮, hzero h𝒜]
    exact ⟨hS, hcard⟩
  | succ r ih =>
    rw [filter_symmDiff_le_add_one h𝒮, filter_symmDiff_le_add_one h𝒜]
    exact ⟨mem_filter_symmDiff_le_one_of_simplicialKey_lt ih.1,
      card_filter_symmDiff_le_one_le_of_initSeg (filter_subset _ _) (filter_subset _ _) ih.1 ih.2⟩

/-- **Harper's theorem for the vertex boundary** (Boucheron, Lugosi and Massart, Theorem 7.6): the
initial segments of the simplicial order have the smallest vertex boundaries among the families of
the same size. -/
theorem card_filter_symmDiff_eq_one_le_of_initSeg {𝒜 𝒮 : Finset (Finset ι)}
    (h𝒜 : 𝒜 ⊆ s.powerset) (h𝒮 : 𝒮 ⊆ s.powerset)
    (hS : ∀ t ∈ 𝒮, ∀ u ∈ s.powerset, simplicialKey u < simplicialKey t → u ∈ 𝒮)
    (hcard : #𝒮 = #𝒜) :
    #{t ∈ s.powerset \ 𝒮 | ∃ u ∈ 𝒮, #(t ∆ u) = 1} ≤
      #{t ∈ s.powerset \ 𝒜 | ∃ u ∈ 𝒜, #(t ∆ u) = 1} := by
  have hdisj (ℬ : Finset (Finset ι)) :
      Disjoint ℬ {t ∈ s.powerset \ ℬ | ∃ u ∈ ℬ, #(t ∆ u) = 1} :=
    disjoint_left.2 fun t ht ht' ↦ (mem_sdiff.1 (mem_filter.1 ht').1).2 ht
  have h := card_filter_symmDiff_le_one_le_of_initSeg h𝒜 h𝒮 hS hcard.le
  rw [← union_filter_symmDiff_eq_one h𝒜, ← union_filter_symmDiff_eq_one h𝒮,
    card_union_of_disjoint (hdisj _), card_union_of_disjoint (hdisj _), hcard] at h
  exact Nat.le_of_add_le_add_left h

/-- The minimal families need not be initial segments. For two elements, the family `{∅, {0}}` is
not an initial segment, and its vertex boundary has the same size as for the initial segment
`{∅, {1}}`. The book states at the end of Exercise 7.13 that the boundary of such an exceptional
family is larger. -/
theorem card_filter_symmDiff_eq_one_eq_of_fin_two :
    #{t ∈ (univ : Finset (Fin 2)).powerset \ {∅, {0}} |
        ∃ u ∈ ({∅, {0}} : Finset (Finset (Fin 2))), #(t ∆ u) = 1} =
      #{t ∈ (univ : Finset (Fin 2)).powerset \ {∅, {1}} |
        ∃ u ∈ ({∅, {1}} : Finset (Finset (Fin 2))), #(t ∆ u) = 1} := by
  decide

end Finset
