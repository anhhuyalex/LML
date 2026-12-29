/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimConvexSets
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimPolygons
import Mathlib.Data.Finset.Max
import TauCeti.LinearAlgebra.LinearIndependent.Extend

/-!
# The VC dimension of the intersections of `k` half-spaces

In every space of dimension at least two over a linearly ordered field, the intersections of `k ≥ 1`
closed half-spaces shatter `2 k + 1` points. In a real plane this number is the VC dimension.

The points are taken on a parabola `t ↦ t a + t² b`. A half-space can remove the points with
parameters in any open interval, or keep only those in a closed interval, because these conditions
are quadratic inequalities in `t`. So the statement is about finite sets of parameters: a subset of
`2 k` points of a linear order is obtained by removing `k` open intervals, one for each block of
points outside of the subset, and one more point is gained by a closed interval.

## Main results

* `Finset.exists_forall_mem_iff_forall_notMem_Ioo`: subsets of `2 k` points of a linear order.
* `Set.le_vcDimSet_setOf_iInter_halfSpace`: `k` half-spaces shatter `2 k + 1` points.
* `Set.vcDimSet_setOf_iInter_halfSpace`: the VC dimension in the plane is `2 k + 1`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.5(d), for
  triangles.
-/

open Module Set

public section

/-- One interval `(p, q)` removes the first block of points outside of `S`. The points up to `q` are
then settled, and at least two points are settled if points after `q` remain. -/
private lemma Finset.exists_Ioo_first_block {α : Type*} [LinearOrder α] (S : Set α) {m M : α}
    (hmM : m ≤ M) (T : Finset α) (hT : ∀ t ∈ T, t ∈ Set.Ioo m M) :
    ∃ p q, m ≤ p ∧ p ≤ q ∧ q ≤ M ∧ (T.filter (q < ·)).card ≤ T.card - 2 ∧
      ∀ t ∈ T, t ≤ q → (t ∈ S ↔ t ∉ Set.Ioo p q) := by
  classical
  have hM : (T.filter (M < ·)).card = 0 := by
    simpa [Finset.filter_eq_empty_iff] using fun t ht ↦ (hT t ht).2.le
  by_cases hA : (T.filter (· ∉ S)).Nonempty
  swap
  · refine ⟨M, M, hmM, le_rfl, le_rfl, by omega, fun t ht _ ↦ ?_⟩
    simpa using not_not.1 fun h ↦ hA ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
  -- `a` is the first point outside of `S`, and `p` is the last point before `a`.
  obtain ⟨a, ha, hamin⟩ := (T.filter (· ∉ S)).exists_min_image id hA
  simp only [Finset.mem_filter, id, and_imp] at ha hamin
  obtain ⟨p, hp, hpmax⟩ := (insert m (T.filter (· < a))).exists_max_image id ⟨m, by simp⟩
  have hpa : p < a := by
    rcases Finset.mem_insert.1 hp with rfl | h
    · exact (hT a ha.1).1
    · exact (Finset.mem_filter.1 h).2
  have hlt {t : α} (ht : t ∈ T) (hta : t < a) : t ∈ S ∧ t ≤ p :=
    ⟨by_contra fun h ↦ (hamin t ht h).not_gt hta, hpmax t (by simp [ht, hta])⟩
  -- `q` is the first point of `S` after `a`, or `M` if there is none.
  obtain ⟨q, haq, hqM, hcard, hq⟩ : ∃ q, a < q ∧ q ≤ M ∧ (T.filter (q < ·)).card ≤ T.card - 2 ∧
      ∀ t ∈ T, a ≤ t → t ≤ q → (t ∈ S ↔ t = q) := by
    by_cases hB : (T.filter fun t ↦ a < t ∧ t ∈ S).Nonempty
    · obtain ⟨s, hs, hsmin⟩ := (T.filter fun t ↦ a < t ∧ t ∈ S).exists_min_image id hB
      simp only [Finset.mem_filter, id, and_imp] at hs hsmin
      refine ⟨s, hs.2.1, (hT s hs.1).2.le, ?_, fun t ht hat hts ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ hs.2.2⟩⟩
      · have hsub : T.filter (s < ·) ⊆ (T.erase a).erase s := fun t ht ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
          simp [h1, h2.ne', (hs.2.1.trans h2).ne']
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (by simp [hs.1, hs.2.1.ne']),
          Finset.card_erase_of_mem ha.1] at this
      · exact hts.antisymm (hsmin t ht (hat.lt_of_ne fun h' ↦ ha.2 (h' ▸ h)) h)
    · refine ⟨M, (hT a ha.1).2, le_rfl, by omega, fun t ht hat _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · exact absurd ⟨t, Finset.mem_filter.2 ⟨ht, hat.lt_of_ne fun h' ↦ ha.2 (h' ▸ h), h⟩⟩ hB
      · exact absurd h (hT t ht).2.ne
  refine ⟨p, q, hpmax m (by simp), (hpa.trans haq).le, hqM, hcard, fun t ht htq ↦ ?_⟩
  rcases lt_or_ge t a with hta | hat
  · simp [(hlt ht hta).1, (hlt ht hta).2]
  · simp [hq t ht hat htq, hpa.trans_le hat, htq.ge_iff_eq, eq_comm]

/-- **Removing intervals from a finite set.** Let `T` be a set of at most `2 k` points of a linear
order, all between `m` and `M`. Every subset of `T` is what remains of `T` after the removal of `k`
open intervals with endpoints between `m` and `M`. -/
theorem Finset.exists_forall_mem_iff_forall_notMem_Ioo {α : Type*} [LinearOrder α] (S : Set α)
    {m M : α} (hmM : m ≤ M) (k : ℕ) (T : Finset α) (hT : ∀ t ∈ T, t ∈ Set.Ioo m M)
    (hk : T.card ≤ 2 * k) :
    ∃ c d : Fin k → α, (∀ i, m ≤ c i ∧ c i ≤ d i ∧ d i ≤ M) ∧
      ∀ t ∈ T, t ∈ S ↔ ∀ i, t ∉ Set.Ioo (c i) (d i) := by
  induction k generalizing m T with
  | zero =>
    obtain rfl : T = ∅ := by simpa using hk
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨p, q, hmp, hpq, hqM, hcard, hq⟩ := T.exists_Ioo_first_block S hmM hT
    obtain ⟨c, d, hcd, h⟩ := ih (m := q) hqM (T.filter (q < ·))
      (fun t ht ↦ ⟨(Finset.mem_filter.1 ht).2, (hT t (Finset.mem_filter.1 ht).1).2⟩) (by omega)
    refine ⟨Fin.cons p c, Fin.cons q d, Fin.cases ⟨hmp, hpq, hqM⟩
      fun i ↦ ⟨(hmp.trans hpq).trans (hcd i).1, (hcd i).2⟩, fun t ht ↦ ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    rcases lt_or_ge q t with hqt | htq
    · rw [h t (Finset.mem_filter.2 ⟨ht, hqt⟩)]
      simp [hqt.le]
    · have hout (i : Fin k) : t ∉ Set.Ioo (c i) (d i) := fun h ↦
        (h.1.trans_le htq).not_ge (hcd i).1
      simp only [hout, not_false_eq_true, implies_true, and_true, hq t ht htq]

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E]
  [Module K E]

/-- A half-space which removes the points of a parabola with parameters in an open interval. -/
private lemma exists_halfSpace_notMem_Ioo {a b : E} (h : LinearIndependent K ![a, b]) {c d : K}
    (hcd : c ≤ d) : ∃ p : Dual K E × K, ∀ t : K, p.2 ≤ p.1 (t • a + t ^ 2 • b) ↔ t ∉ Ioo c d := by
  obtain ⟨φ, hφ⟩ := h.exists_linearMap_forall_apply_eq ![-(c + d), 1]
  have ha : φ a = -(c + d) := hφ 0
  have hb : φ b = 1 := hφ 1
  refine ⟨(φ, -(c * d)), fun t ↦ ?_⟩
  have e : φ (t • a + t ^ 2 • b) - -(c * d) = (t - c) * (t - d) := by
    simp [ha, hb]
    ring
  rw [← sub_nonneg, e, mem_Ioo, not_and_or, not_lt, not_lt]
  constructor
  · intro h
    by_contra! h'
    exact h.not_gt (mul_neg_of_pos_of_neg (sub_pos.2 h'.1) (sub_neg.2 h'.2))
  · rintro (h | h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (h.trans hcd))
    · exact mul_nonneg (sub_nonneg.2 (hcd.trans h)) (sub_nonneg.2 h)

/-- A half-space which keeps the points of a parabola with parameters in a closed interval. -/
private lemma exists_halfSpace_mem_Icc {a b : E} (h : LinearIndependent K ![a, b]) {c d : K}
    (hcd : c ≤ d) : ∃ p : Dual K E × K, ∀ t : K, p.2 ≤ p.1 (t • a + t ^ 2 • b) ↔ t ∈ Icc c d := by
  obtain ⟨φ, hφ⟩ := h.exists_linearMap_forall_apply_eq ![c + d, -1]
  have ha : φ a = c + d := hφ 0
  have hb : φ b = -1 := hφ 1
  refine ⟨(φ, c * d), fun t ↦ ?_⟩
  have e : φ (t • a + t ^ 2 • b) - c * d = (t - c) * (d - t) := by
    simp [ha, hb]
    ring
  rw [← sub_nonneg, e, mem_Icc]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)⟩
  · by_contra! h'
    exact h.not_gt (mul_neg_of_neg_of_pos (sub_neg.2 h') (sub_pos.2 (h'.trans_le hcd)))
  · by_contra! h'
    exact h.not_gt (mul_neg_of_pos_of_neg (sub_pos.2 (hcd.trans_lt h')) (sub_neg.2 h'))

/-- The case that the first point is not in the subset: keep the interval between the first and the
last point of the subset, and remove `k` intervals inside of it. -/
private lemma exists_halfSpaces_of_first_notMem {a b : E} (h : LinearIndependent K ![a, b]) {k : ℕ}
    {T : Finset K} (hT : T.card = 2 * k + 3) {S : Set K} {t₀ : K} (ht₀ : t₀ ∈ T)
    (hmin : ∀ t ∈ T, t₀ ≤ t) (h₀ : t₀ ∉ S) (hS : ∃ t ∈ T, t ∈ S) :
    ∃ p : Fin (k + 1) → Dual K E × K,
      ∀ t ∈ T, t ∈ S ↔ ∀ i, (p i).2 ≤ (p i).1 (t • a + t ^ 2 • b) := by
  classical
  replace hS : (T.filter (· ∈ S)).Nonempty := by simpa [Finset.Nonempty] using hS
  obtain ⟨u, hu, humin⟩ := (T.filter (· ∈ S)).exists_min_image id hS
  obtain ⟨v, hv, hvmax⟩ := (T.filter (· ∈ S)).exists_max_image id hS
  simp only [Finset.mem_filter, id, and_imp] at hu hv humin hvmax
  have huv := humin v hv.1 hv.2
  have hcard : (T.filter fun t ↦ u < t ∧ t < v).card ≤ 2 * k := by
    rcases huv.eq_or_lt with rfl | huv
    · simp [Finset.filter_eq_empty_iff.2 fun t _ (h : u < t ∧ t < u) ↦ lt_asymm h.1 h.2]
    have hsub : (T.filter fun t ↦ u < t ∧ t < v) ⊆ ((T.erase t₀).erase u).erase v := fun t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
      simp [h1, h2.ne', h3.ne, ((hmin u hu.1).trans_lt h2).ne']
    have := Finset.card_le_card hsub
    have hut : u ≠ t₀ := fun h ↦ h₀ (h ▸ hu.2)
    have hvt : v ≠ t₀ := fun h ↦ h₀ (h ▸ hv.2)
    rw [Finset.card_erase_of_mem (by simp [hv.1, huv.ne', hvt]),
      Finset.card_erase_of_mem (by simp [hu.1, hut]), Finset.card_erase_of_mem ht₀] at this
    omega
  obtain ⟨c, d, hcd, hcut⟩ := (T.filter fun t ↦ u < t ∧ t < v)
    |>.exists_forall_mem_iff_forall_notMem_Ioo S huv k
      (fun t ht ↦ (Finset.mem_filter.1 ht).2) hcard
  choose p hp using fun i ↦ exists_halfSpace_notMem_Ioo h (hcd i).2.1
  obtain ⟨q, hq⟩ := exists_halfSpace_mem_Icc h huv
  refine ⟨Fin.cons q p, fun t ht ↦ ?_⟩
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hp, hq]
  by_cases htI : t ∈ Icc u v
  swap
  · simpa [htI] using fun hS ↦ htI ⟨humin t ht hS, hvmax t ht hS⟩
  rcases htI.1.eq_or_lt with rfl | hut
  · simpa [hu.2, huv] using fun i hi ↦ absurd hi (hcd i).1.not_gt
  rcases htI.2.eq_or_lt with rfl | htv
  · simpa [hv.2, huv] using fun i _ ↦ (hcd i).2.2
  · simpa [htI] using hcut t (Finset.mem_filter.2 ⟨ht, hut, htv⟩)

/-- Every subset of `2 k + 3` points of a parabola is cut out by `k + 1` half-spaces. -/
private lemma exists_forall_mem_iff_forall_halfSpace {a b : E} (h : LinearIndependent K ![a, b])
    (k : ℕ) (T : Finset K) (hT : T.card = 2 * k + 3) (S : Set K) :
    ∃ p : Fin (k + 1) → Dual K E × K,
      ∀ t ∈ T, t ∈ S ↔ ∀ i, (p i).2 ≤ (p i).1 (t • a + t ^ 2 • b) := by
  classical
  have hne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨t₀, ht₀, hmin⟩ := T.exists_min_image id hne
  simp only [id] at hmin
  by_cases h₀ : t₀ ∈ S
  · -- The first point is in `S`: remove `k + 1` intervals to the right of it.
    obtain ⟨M, hM⟩ := exists_gt (T.max' hne)
    have hMT {t : K} (ht : t ∈ T) : t < M := (T.le_max' t ht).trans_lt hM
    obtain ⟨c, d, hcd, hcut⟩ := (T.erase t₀).exists_forall_mem_iff_forall_notMem_Ioo S (hMT ht₀).le
      (k + 1) (fun t ht ↦ ⟨(hmin t (Finset.mem_of_mem_erase ht)).lt_of_ne
        (Finset.ne_of_mem_erase ht).symm, hMT (Finset.mem_of_mem_erase ht)⟩)
      (by rw [Finset.card_erase_of_mem ht₀]; omega)
    choose p hp using fun i ↦ exists_halfSpace_notMem_Ioo h (hcd i).2.1
    refine ⟨p, fun t ht ↦ ?_⟩
    simp only [hp]
    rcases eq_or_ne t t₀ with rfl | hne
    · simpa [h₀] using fun i hi ↦ absurd hi (hcd i).1.not_gt
    · exact hcut t (Finset.mem_erase.2 ⟨hne, ht⟩)
  by_cases hS : (T.filter (· ∈ S)).Nonempty
  · exact exists_halfSpaces_of_first_notMem h hT ht₀ hmin h₀ (by simpa [Finset.Nonempty] using hS)
  · -- No point is in `S`.
    obtain ⟨m, hm⟩ := exists_lt t₀
    obtain ⟨M, hM⟩ := exists_gt (T.max' hne)
    have hmM := hm.trans ((T.le_max' t₀ ht₀).trans_lt hM)
    obtain ⟨p, hp⟩ := exists_halfSpace_notMem_Ioo h hmM.le
    refine ⟨fun _ ↦ p, fun t ht ↦ ?_⟩
    have ht' : t ∉ S := fun hS' ↦ hS ⟨t, Finset.mem_filter.2 ⟨ht, hS'⟩⟩
    simp only [hp, ht', false_iff, forall_const, not_not]
    exact ⟨hm.trans_le (hmin t ht), (T.le_max' t ht).trans_lt hM⟩

/-- **`k` half-spaces shatter `2 k + 1` points** in every space of dimension at least two over a
linearly ordered field, for `k ≥ 1`. -/
theorem Set.le_vcDimSet_setOf_iInter_halfSpace (hE : 1 < Module.rank K E) (ι : Type*) [Fintype ι]
    [Nonempty ι] :
    (2 * Fintype.card ι + 1 : ℕ) ≤
      {A : Set E | ∃ p : ι → Dual K E × K, A = ⋂ i, {x | (p i).2 ≤ (p i).1 x}}.vcDimSet := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → E, LinearIndependent K v :=
    Module.le_rank_iff.1 (by exact_mod_cast Order.succ_le_of_lt hE)
  have hab : LinearIndependent K ![v 0, v 1] := by
    convert hv
    ext i
    fin_cases i <;> rfl
  let e : K ↪ E := ⟨fun t ↦ t • v 0 + t ^ 2 • v 1,
    (convexIndependent_smul_add_sq_smul hab).injective⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let σ : ι ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  let T : Finset K := (Finset.range (2 * k + 3)).map Nat.castEmbedding
  have hT : T.card = 2 * k + 3 := by simp [T]
  have hcard : (T.map e).card = 2 * Fintype.card ι + 1 := by
    rw [Finset.card_map, hT, hk]
    omega
  rw [← hcard]
  refine card_le_vcDimSet fun u _ ↦ ?_
  obtain ⟨p, hp⟩ := exists_forall_mem_iff_forall_halfSpace hab k T hT {t | e t ∈ u}
  refine ⟨_, ⟨p ∘ σ, rfl⟩, fun x hx ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hx
  have := hp t ht
  simp only [mem_iInter, mem_ofPred_eq, Function.comp_apply] at this ⊢
  rw [this, σ.forall_congr_left]
  simp [e]

/-- **The VC dimension of the intersections of `k` closed half-planes is `2 k + 1`**, for
`k ≥ 1`. -/
theorem Set.vcDimSet_setOf_iInter_halfSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : finrank ℝ E = 2) (ι : Type*) [Fintype ι] [Nonempty ι] :
    {A : Set E | ∃ p : ι → Dual ℝ E × ℝ, A = ⋂ i, {x | (p i).2 ≤ (p i).1 x}}.vcDimSet =
      (2 * Fintype.card ι + 1 : ℕ) := by
  refine le_antisymm ((vcDimSet_mono ?_).trans (vcDimSet_setOf_iInter_convex_le hE ι))
    (le_vcDimSet_setOf_iInter_halfSpace ?_ ι)
  · rintro _ ⟨p, rfl⟩
    refine ⟨fun i ↦ {x | (p i).2 ≤ (p i).1 x}, fun i ↦ ⟨?_, ?_⟩, rfl⟩
    · exact convex_halfSpace_ge (p i).1.isLinear _
    · simpa only [compl_ofPred, not_le] using convex_halfSpace_lt (p i).1.isLinear (p i).2
  · exact_mod_cast lt_rank_of_lt_finrank (n := 1) (by rw [hE]; norm_num)

end
