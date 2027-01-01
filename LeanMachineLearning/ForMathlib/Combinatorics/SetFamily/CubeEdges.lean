/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Grade
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The number of edges of a family of sets

A family `𝒜` of finite sets spans a subgraph of the cube: its edges are the pairs `s ⋖ t` in `𝒜`,
where `t` is `s` with one more element. For the traces of a class of sets on a sample this is the
one-inclusion graph of Haussler, Littlestone and Warmuth.

* `Finset.card_covBy_le_mul_card`: a family that shatters no set with more than `V` elements has at
  most `V * #𝒜` edges.
* `Finset.sum_sum_min_insert_le_mul_sum`: the same with weights for the sets.
* `Finset.two_mul_card_covBy_mul_log_le`: **the edge isoperimetric inequality of the cube**: there
  are at most `#𝒜 * log₂ #𝒜 / 2` edges.
* `Finset.exists_vcDim_mul_card_lt_two_mul_card_covBy`: the bound `V * #𝒜 / 2` is false.
* `Real.mul_log_add_mul_log_add_le`: `m log m + n log n + 2 m log 2 ≤ (m + n) log (m + n)` for
  `0 ≤ m ≤ n`.

Both bounds are proved by induction on the ground set. The edges of `𝒜` are those of its two
sections at an element `a` and the sets that are in both sections. The number of edges is
supermodular, so the sections can be replaced by their union and their intersection.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.12.
* D. Haussler, N. Littlestone and M. Warmuth, *Predicting {0,1}-functions on randomly drawn
  points*, Information and Computation **115** (1994), 248–292.
-/

public section

/-- `m log m + n log n + 2 m log 2 ≤ (m + n) log (m + n)` for `0 ≤ m ≤ n`. -/
theorem Real.mul_log_add_mul_log_add_le {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n) :
    m * Real.log m + n * Real.log n + 2 * Real.log 2 * m ≤ (m + n) * Real.log (m + n) := by
  rcases hm.eq_or_lt with rfl | hm
  · simp
  have hn := hm.trans_le hmn
  have h1 : m * (Real.log 2 + Real.log m) ≤ m * Real.log (m + n) := by
    rw [← Real.log_mul two_ne_zero hm.ne']
    gcongr
    linarith
  have h2 : n * (m / n * Real.log 2 + Real.log n) ≤ n * Real.log (m + n) := by
    have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := m / n)
      (by positivity) ((div_le_one hn).2 hmn)
    have h' := Real.log_le_log (by positivity) h
    rw [one_add_one_eq_two, Real.log_rpow two_pos] at h'
    have h3 : Real.log (m + n) = Real.log (1 + m / n * 1) + Real.log n := by
      rw [← Real.log_mul (by positivity) hn.ne']
      congr 1; field_simp; ring
    rw [h3]
    gcongr
  have h3 : n * (m / n * Real.log 2) = m * Real.log 2 := by field_simp
  linarith

namespace Finset

variable {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {a : α}

/-- **The number of related pairs in a finite set is supermodular.** -/
theorem card_filter_product_add_card_filter_product_le {β : Type*} [DecidableEq β]
    (r : β → β → Prop) [DecidableRel r] (s t : Finset β) :
    #{p ∈ s ×ˢ s | r p.1 p.2} + #{p ∈ t ×ˢ t | r p.1 p.2} ≤
      #{p ∈ (s ∪ t) ×ˢ (s ∪ t) | r p.1 p.2} + #{p ∈ (s ∩ t) ×ˢ (s ∩ t) | r p.1 p.2} := by
  rw [← card_union_add_card_inter]
  gcongr
  · intro p; simp only [mem_union, mem_filter, mem_product]; tauto
  · intro p; simp only [mem_inter, mem_filter, mem_product]; tauto

/-- A set shattered by the union of the two sections of a family is shattered by the family. -/
theorem Shatters.of_memberSubfamily_union {s : Finset α}
    (h : (𝒜.memberSubfamily a ∪ 𝒜.nonMemberSubfamily a).Shatters s) : 𝒜.Shatters s := by
  have has : a ∉ s := by
    obtain ⟨t, ht, hst⟩ := h.exists_superset
    rcases mem_union.1 ht with ht | ht
    · exact fun h ↦ (mem_memberSubfamily.1 ht).2 (hst h)
    · exact fun h ↦ (mem_nonMemberSubfamily.1 ht).2 (hst h)
  intro t ht
  obtain ⟨u, hu, rfl⟩ := h ht
  rcases mem_union.1 hu with hu | hu
  · exact ⟨insert a u, (mem_memberSubfamily.1 hu).1, inter_insert_of_notMem has⟩
  · exact ⟨u, (mem_nonMemberSubfamily.1 hu).1, rfl⟩

/-- If the intersection of the two sections at `a` shatters `s`, then the family shatters
`insert a s`. -/
theorem Shatters.insert_of_memberSubfamily_inter {s : Finset α}
    (h : (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a).Shatters s) :
    a ∉ s ∧ 𝒜.Shatters (insert a s) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · obtain ⟨t, ht, hst⟩ := h.exists_superset
    exact fun h ↦ (mem_memberSubfamily.1 (mem_inter.1 ht).1).2 (hst h)
  obtain ⟨u, hu, hsu⟩ := h (subset_insert_iff.1 ht)
  rw [mem_inter, mem_memberSubfamily, mem_nonMemberSubfamily] at hu
  by_cases ha : a ∈ t
  · exact ⟨insert a u, hu.1.1, by rw [← insert_inter_distrib, hsu, insert_erase ha]⟩
  · exact ⟨u, hu.2.1, by rw [insert_inter_of_notMem hu.2.2, hsu, erase_eq_self.2 ha]⟩

private theorem subfamily_subset {u : Finset α} (h : 𝒜 ⊆ (insert a u).powerset) :
    𝒜.memberSubfamily a ⊆ u.powerset ∧ 𝒜.nonMemberSubfamily a ⊆ u.powerset := by
  constructor <;> intro s hs
  · rw [mem_memberSubfamily] at hs
    exact mem_powerset.2 ((insert_subset_insert_iff hs.2).1 (mem_powerset.1 (h hs.1)))
  · rw [mem_nonMemberSubfamily] at hs
    exact mem_powerset.2 ((subset_insert_iff_of_notMem hs.2).1 (mem_powerset.1 (h hs.1)))

private theorem insert_covBy_insert_iff {s t : Finset α} (hs : a ∉ s) (ht : a ∉ t) :
    insert a s ⋖ insert a t ↔ s ⋖ t := by
    simp only [Finset.covBy_iff_card_sdiff_eq_one, insert_subset_insert_iff hs]
    rw [insert_sdiff_insert, sdiff_insert_of_notMem ht]
private theorem insert_eq_of_covBy {s t : Finset α} (h : s ⋖ t) (hs : a ∉ s) (ht : a ∈ t) :
    insert a s = t :=
  (h.eq_or_eq (subset_insert _ _) (insert_subset ht h.le)).resolve_left fun h' ↦
    hs (h' ▸ mem_insert_self _ _)

variable [DecidableRel ((· ⋖ ·) : Finset α → Finset α → Prop)]

private theorem card_covBy_memberSubfamily (a : α) (𝒜 : Finset (Finset α)) :
    #{p ∈ 𝒜.memberSubfamily a ×ˢ 𝒜.memberSubfamily a | p.1 ⋖ p.2} =
    #{p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⋖ p.2 ∧ a ∈ p.1} := by
  refine card_nbij' (fun p ↦ (insert a p.1, insert a p.2)) (fun p ↦ (p.1.erase a, p.2.erase a))
    ?_ ?_ ?_ ?_
  · rintro ⟨s, t⟩ h
    simp only [coe_filter, mem_product, mem_memberSubfamily, Set.mem_ofPred_eq] at h ⊢
    exact ⟨⟨h.1.1.1, h.1.2.1⟩, (insert_covBy_insert_iff h.1.1.2 h.1.2.2).2 h.2, mem_insert_self _ _⟩
  · rintro ⟨s, t⟩ h
    simp only [coe_filter, mem_product, mem_memberSubfamily, Set.mem_ofPred_eq] at h ⊢
    have hat : a ∈ t := h.2.1.le h.2.2
    refine ⟨⟨⟨by rw [insert_erase h.2.2]; exact h.1.1, notMem_erase _ _⟩,
      by rw [insert_erase hat]; exact h.1.2, notMem_erase _ _⟩, ?_⟩
    rw [← insert_covBy_insert_iff (notMem_erase _ _) (notMem_erase _ _),
      insert_erase h.2.2, insert_erase hat]
    exact h.2.1
  · rintro ⟨s, t⟩ h
    simp only [coe_filter, mem_product, mem_memberSubfamily, Set.mem_ofPred_eq] at h
    simp [erase_insert h.1.1.2, erase_insert h.1.2.2]
  · rintro ⟨s, t⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h
    simp [insert_erase h.2.2, insert_erase (h.2.1.le h.2.2)]
private theorem card_memberSubfamily_inter (a : α) (𝒜 : Finset (Finset α)) :
    #(𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) =
    #{p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⋖ p.2 ∧ a ∉ p.1 ∧ a ∈ p.2} := by
  refine card_nbij' (fun s ↦ (s, insert a s)) Prod.fst ?_ ?_ ?_ ?_
  · intro s hs
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_memberSubfamily,
      mem_nonMemberSubfamily] at hs
    simp [hs.1.1, hs.2.1, hs.2.2, covBy_insert hs.2.2]
  · rintro ⟨s, t⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h
    have ht := insert_eq_of_covBy h.2.1 h.2.2.1 h.2.2.2
    simp [ht, h.1.1, h.1.2, h.2.2.1]
  · intro s _; rfl
  · rintro ⟨s, t⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h
    have ht := insert_eq_of_covBy h.2.1 h.2.2.1 h.2.2.2
    simp [ht]
/-- The edges of a family are the edges of its two sections at `a` and one edge in the direction `a`
for each set that is in both sections. -/
theorem card_covBy_eq_add (a : α) (𝒜 : Finset (Finset α)) :
    #{p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⋖ p.2} =
      #{p ∈ 𝒜.memberSubfamily a ×ˢ 𝒜.memberSubfamily a | p.1 ⋖ p.2} +
        #{p ∈ 𝒜.nonMemberSubfamily a ×ˢ 𝒜.nonMemberSubfamily a | p.1 ⋖ p.2} +
          #(𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) := by
  have h2 : #{p ∈ 𝒜.nonMemberSubfamily a ×ˢ 𝒜.nonMemberSubfamily a | p.1 ⋖ p.2} =
      #{p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⋖ p.2 ∧ a ∉ p.2} := by
    congr 1
    ext ⟨s, t⟩
    simp only [mem_filter, mem_product, mem_nonMemberSubfamily]
    exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.1.2.1⟩, h.2, h.1.2.2⟩,
      fun h ↦ ⟨⟨⟨h.1.1, fun hs ↦ h.2.2 (h.2.1.le hs)⟩, h.1.2, h.2.2⟩, h.2.1⟩⟩
  rw [card_covBy_memberSubfamily, h2, card_memberSubfamily_inter]
  rw [← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1
    ext ⟨s, t⟩
    simp only [mem_filter, mem_product, mem_union]
    by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht]
  · rw [disjoint_left]; rintro ⟨s, t⟩; simp only [mem_union, mem_filter]; tauto
  · rw [disjoint_left]; rintro ⟨s, t⟩ h h'; simp only [mem_filter] at h h'
    exact h'.2.2 (h.2.1.le h.2.2)

/-- **The density of a one-inclusion graph**: a family that shatters no set with more than `V`
elements has at most `V` times as many edges as elements. -/
theorem card_covBy_le_mul_card {V : ℕ} (hV : ∀ s, 𝒜.Shatters s → #s ≤ V) :
    #{p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⋖ p.2} ≤ V * #𝒜 := by
  obtain ⟨u, hu⟩ : ∃ u : Finset α, 𝒜 ⊆ u.powerset :=
    ⟨𝒜.biUnion id, fun s hs ↦ mem_powerset.2 (subset_biUnion_of_mem id hs)⟩
  induction u using Finset.induction_on generalizing 𝒜 V with
  | empty =>
    rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    rintro ⟨s, t⟩ h hst
    rw [mem_product] at h
    have hs := hu h.1; have ht := hu h.2
    simp only [powerset_empty, mem_singleton] at hs ht
    exact hst.ne (hs.trans ht.symm)
  | insert a u _ ih =>
    obtain ⟨hM, hN⟩ := subfamily_subset hu
    have hU := ih (𝒜 := 𝒜.memberSubfamily a ∪ 𝒜.nonMemberSubfamily a)
      (fun s hs ↦ hV s hs.of_memberSubfamily_union) (union_subset hM hN)
    have hD : #{p ∈ (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) ×ˢ
          (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) | p.1 ⋖ p.2} +
        #(𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) ≤
        V * #(𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) := by
      rcases (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a).eq_empty_or_nonempty with h | h
      · simp [h]
      have hV1 (s : Finset α) (hs : (𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a).Shatters s) :
          #s + 1 ≤ V := by
        obtain ⟨has, hs'⟩ := hs.insert_of_memberSubfamily_inter
        simpa [card_insert_of_notMem has] using hV _ hs'
      have hV0 := hV1 ∅ (shatters_empty.2 h)
      obtain ⟨W, rfl⟩ : ∃ W, V = W + 1 := ⟨V - 1, by simp at hV0; lia⟩
      have := ih (𝒜 := 𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) (V := W)
        (fun s hs ↦ Nat.le_of_succ_le_succ (hV1 s hs)) (inter_subset_left.trans hM)
      rw [add_one_mul]
      lia
    have hE := card_filter_product_add_card_filter_product_le ((· ⋖ ·) : Finset α → Finset α → Prop)
      (𝒜.memberSubfamily a) (𝒜.nonMemberSubfamily a)
    have hc : V * #𝒜 = V * #(𝒜.memberSubfamily a ∪ 𝒜.nonMemberSubfamily a) +
        V * #(𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) := by
      rw [← mul_add, card_union_add_card_inter, card_memberSubfamily_add_card_nonMemberSubfamily]
    rw [card_covBy_eq_add a, hc]
    lia

omit [DecidableRel ((· ⋖ ·) : Finset α → Finset α → Prop)] in
/-- **The density of a one-inclusion graph, with weights**: give each subset `t` of a finite type
the weight `w t`, and each edge of the cube the smaller weight of its two ends. If the sets of
positive weight shatter no set with more than `V` elements, then the weight of all edges is at most
`V` times the weight of all sets. -/
theorem sum_sum_min_insert_le_mul_sum [Fintype α] {V : ℕ} (w : Finset α → ℕ)
    (hV : ∀ s, Shatters {t | w t ≠ 0} s → #s ≤ V) :
    ∑ i, ∑ t with i ∉ t, min (w t) (w (insert i t)) ≤ V * ∑ t, w t := by
  classical
  set N := ∑ t, w t
  have hN (t) : w t ≤ N := single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (mem_univ t)
  -- The layers of the weight.
  have hlayer {m : ℕ} (hm : m ≤ N) : m = ∑ r ∈ range N, if r < m then 1 else 0 := by
    rw [sum_boole, show {r ∈ range N | r < m} = range m by ext; simp; omega]
    simp
  have hedge (r : ℕ) : ∑ i, ∑ t with i ∉ t, (if r < min (w t) (w (insert i t)) then 1 else 0) =
      #{p ∈ ({t | r < w t} : Finset (Finset α)) ×ˢ ({t | r < w t} : Finset (Finset α)) |
        p.1 ⋖ p.2} := by
    simp_rw [sum_boole, filter_filter, Nat.cast_id]
    rw [← card_sigma]
    refine card_bij (fun p _ ↦ (p.2, insert p.1 p.2)) ?_ ?_ ?_
    · rintro ⟨i, t⟩ h
      simp only [mem_sigma, mem_univ, mem_filter, true_and, lt_min_iff] at h
      simp [h.2.1, h.2.2, covBy_insert h.1]
    · rintro ⟨i, t⟩ h ⟨j, u⟩ h' heq
      simp only [mem_sigma, mem_univ, mem_filter, true_and, lt_min_iff] at h h'
      obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      have : i ∈ insert j t := h2 ▸ mem_insert_self i t
      obtain rfl := (mem_insert.1 this).resolve_right h.1
      rfl
    · rintro ⟨t, u⟩ h
      simp only [mem_filter, mem_product, mem_univ, true_and] at h
      obtain ⟨i, hi, rfl⟩ := covBy_iff_exists_insert.1 h.2
      exact ⟨⟨i, t⟩, by simp [hi, h.1.1, h.1.2], rfl⟩
  calc ∑ i, ∑ t with i ∉ t, min (w t) (w (insert i t))
      = ∑ i, ∑ t with i ∉ t, ∑ r ∈ range N, if r < min (w t) (w (insert i t)) then 1 else 0 :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun t _ ↦ hlayer ((min_le_left _ _).trans (hN t))
    _ = ∑ r ∈ range N, ∑ i, ∑ t with i ∉ t,
          if r < min (w t) (w (insert i t)) then 1 else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ r ∈ range N, V * #({t | r < w t} : Finset (Finset α)) := by
        refine sum_le_sum fun r _ ↦ (hedge r).trans_le (card_covBy_le_mul_card fun s hs ↦ ?_)
        exact hV s (hs.mono_left fun t ht ↦ by simp at ht ⊢; omega)
    _ = V * N := by
        rw [← mul_sum]
        congr 1
        calc ∑ r ∈ range N, #({t | r < w t} : Finset (Finset α)) =
              ∑ r ∈ range N, ∑ t, if r < w t then 1 else 0 := by simp
          _ = N := by rw [sum_comm]; exact sum_congr rfl fun t _ ↦ (hlayer (hN t)).symm

omit [DecidableEq α] in
/-- **The edge isoperimetric inequality of the cube**: a family `𝒜` of finite sets has at most
`#𝒜 * log₂ #𝒜 / 2` edges. -/
theorem two_mul_card_covBy_mul_log_le (𝒜 : Finset (Finset α)) :
    2 * #{p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⋖ p.2} * Real.log 2 ≤ #𝒜 * Real.log #𝒜 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : Finset α, 𝒜 ⊆ u.powerset :=
    ⟨𝒜.biUnion id, fun s hs ↦ mem_powerset.2 (subset_biUnion_of_mem id hs)⟩
  induction u using Finset.induction_on generalizing 𝒜 with
  | empty =>
    rw [filter_eq_empty_iff.2, card_empty]
    · simpa using mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    rintro ⟨s, t⟩ h hst
    rw [mem_product] at h
    have hs := hu h.1; have ht := hu h.2
    simp only [powerset_empty, mem_singleton] at hs ht
    exact hst.ne (hs.trans ht.symm)
  | insert a u _ ih =>
    obtain ⟨hM, hN⟩ := subfamily_subset hu
    have h1 := ih _ hM
    have h2 := ih _ hN
    have hm : (#(𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) : ℝ) ≤ #(𝒜.memberSubfamily a) :=
      mod_cast card_le_card inter_subset_left
    have hn : (#(𝒜.memberSubfamily a ∩ 𝒜.nonMemberSubfamily a) : ℝ) ≤
        #(𝒜.nonMemberSubfamily a) := mod_cast card_le_card inter_subset_right
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [card_covBy_eq_add a, ← card_memberSubfamily_add_card_nonMemberSubfamily a 𝒜]
    push_cast
    rcases le_total (#(𝒜.memberSubfamily a) : ℝ) #(𝒜.nonMemberSubfamily a) with h | h
    · have := Real.mul_log_add_mul_log_add_le (Nat.cast_nonneg _) h
      nlinarith [mul_le_mul_of_nonneg_right hm hlog]
    · have := Real.mul_log_add_mul_log_add_le (Nat.cast_nonneg _) h
      rw [add_comm (#(𝒜.nonMemberSubfamily a) : ℝ)] at this
      nlinarith [mul_le_mul_of_nonneg_right hn hlog]

/-- The family `{∅, {0}, {1}}` has the Vapnik–Chervonenkis dimension one and two edges. So
`V * #𝒜 / 2` is not a bound for the number of edges. -/
theorem exists_vcDim_mul_card_lt_two_mul_card_covBy :
    ∃ 𝒜 : Finset (Finset (Fin 2)), 𝒜.vcDim * #𝒜 <
      2 * #{p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⋖ p.2} := by
  refine ⟨{∅, {0}, {1}}, ?_⟩
  simp only [Finset.covBy_iff_card_sdiff_eq_one]
  decide

end Finset
