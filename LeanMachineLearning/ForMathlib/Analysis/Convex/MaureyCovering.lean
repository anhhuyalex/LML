/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import TauCeti.Analysis.Convex.Maurey
public import TauCeti.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.Positivity.Finset

/-!
# Covering numbers of convex hulls by Maurey's sampling method

Every point `f` of the convex hull of vectors of norm at most `b` in an inner product space is close
to an average of few of these vectors. Dividing the sum of `k` vectors by `k + 1` in place of `k`
gives the error `b / √(k + 1)`, also for `k = 0`. So `k = ⌊b ^ 2 / ε ^ 2⌋` vectors are enough for
the error `ε`. Counting the choices of `k` vectors bounds the covering numbers of the convex hull of
a finite set, without dependence on the dimension of the space.

## Main results

* `TauCeti.exists_norm_add_nsmul_sub_sum_sq_le`: the sampling lemma with an arbitrary start.
* `TauCeti.exists_norm_sub_inv_succ_smul_sum_sq_le`: sampling with the factor `1 / (k + 1)`.
* `TauCeti.externalCoveringNumber_convexHull_range_le`: covering numbers of the convex hull of
  finitely many vectors.
* `TauCeti.externalCoveringNumber_absConvexHull_range_le`: covering numbers of the absolutely convex
  hull of finitely many vectors.
* `TauCeti.externalCoveringNumber_sum_smul_le`: covering numbers of the linear combinations whose
  matrix of coefficients has a bounded sum of the Euclidean norms of its rows.
* `AbsConvex.sum_smul_mem`: combinations with coefficients whose absolute values have sum at most
  `1`.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 16.1.
-/

public section

open Finset Metric Set
open scoped NNReal Pointwise

/-- An absolutely convex nonempty set contains all combinations of its points with real coefficients
whose absolute values have sum at most `1`. -/
theorem AbsConvex.sum_smul_mem {ι E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : AbsConvex ℝ s) (hne : s.Nonempty) {t : Finset ι} {c : ι → ℝ} {x : ι → E}
    (hc : ∑ i ∈ t, |c i| ≤ 1) (hx : ∀ i ∈ t, x i ∈ s) : ∑ i ∈ t, c i • x i ∈ s := by
  rcases (t.sum_nonneg fun i _ ↦ abs_nonneg (c i)).eq_or_lt with h0 | h0
  · have hz : ∑ i ∈ t, c i • x i = 0 := sum_eq_zero fun i hi ↦ by
      rw [abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (c i)).1 h0.symm i hi),
        zero_smul]
    exact hz ▸ hs.1.zero_mem hne
  · have hmem := hs.2.centerMass_mem (t := t) (w := fun i ↦ |c i|)
      (z := fun i ↦ (SignType.sign (c i) : ℝ) • x i) (fun i _ ↦ abs_nonneg _) h0 fun i hi ↦
        hs.1.smul_mem (by
          rcases lt_trichotomy (c i) 0 with h | h | h <;> simp [h]) (hx i hi)
    have heq : ∑ i ∈ t, c i • x i = (∑ i ∈ t, |c i|) •
        t.centerMass (fun i ↦ |c i|) fun i ↦ (SignType.sign (c i) : ℝ) • x i := by
      rw [Finset.centerMass, smul_inv_smul₀ h0.ne']
      exact sum_congr rfl fun i _ ↦ by rw [smul_smul, abs_mul_sign]
    rw [heq]
    exact hs.1.smul_mem (by rwa [Real.norm_of_nonneg h0.le]) hmem

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Sampling

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → E} {f : E}

/-- **Maurey's sampling lemma with a start vector.** For nonnegative weights `w` of sum `1` and
points `z i` with barycentre `f`, for every vector `u` and every `k` there are `k` indices, with
repetitions allowed, such that the squared norm of `u + ∑ l, (f - z (j l))` is at most
`‖u‖ ^ 2 + k * (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2)`. The vector `u = 0` gives
`TauCeti.exists_norm_nsmul_sub_sum_sq_le`. -/
theorem exists_norm_add_nsmul_sub_sum_sq_le (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hf : ∑ i, w i • z i = f) (u : E) (k : ℕ) :
    ∃ j : Fin k → ι, ‖u + (k • f - ∑ l, z (j l))‖ ^ 2 ≤
      ‖u‖ ^ 2 + k * (∑ i, w i * ‖z i‖ ^ 2 - ‖f‖ ^ 2) := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, -, hi⟩ := univ.exists_le_sum_smul_of_sum_eq_one (fun i _ ↦ hw₀ i) hw
      fun i ↦ ‖(u + (k • f - ∑ l, z (j l))) + (f - z i)‖ ^ 2
    simp only [smul_eq_mul] at hi
    rw [sum_mul_norm_add_sub_sq hw hf] at hi
    refine ⟨Fin.cons i j, ?_⟩
    have hsum : u + ((k + 1) • f - ∑ l, z (Fin.cons (α := fun _ ↦ ι) i j l)) =
        (u + (k • f - ∑ l, z (j l))) + (f - z i) := by
      rw [Fin.sum_univ_succ, succ_nsmul]
      simp only [Fin.cons_zero, Fin.cons_succ]
      abel
    rw [hsum, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact hi.trans (add_le_add_left hj _)

/-- **Maurey's sampling lemma with the factor `1 / (k + 1)`.** If `f` is in the convex hull of a set
of vectors of norm at most `b`, then for every `k`, also for `k = 0`, there are `k` vectors of the
set whose sum divided by `k + 1` has squared distance at most `b ^ 2 / (k + 1)` from `f`. -/
theorem exists_norm_sub_inv_succ_smul_sum_sq_le {G : Set E} {b : ℝ} (hG : ∀ g ∈ G, ‖g‖ ≤ b)
    (hf : f ∈ convexHull ℝ G) (k : ℕ) :
    ∃ g : Fin k → E, (∀ i, g i ∈ G) ∧
      ‖f - ((k : ℝ) + 1)⁻¹ • ∑ i, g i‖ ^ 2 ≤ b ^ 2 / (k + 1) := by
  obtain ⟨ι, _, w, z, hw₀, hw, hz, hf⟩ := mem_convexHull_iff_exists_fintype.1 hf
  obtain ⟨j, hj⟩ := exists_norm_add_nsmul_sub_sum_sq_le hw₀ hw hf f k
  refine ⟨fun l ↦ z (j l), fun l ↦ hz (j l), ?_⟩
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hV : ∑ i, w i * ‖z i‖ ^ 2 ≤ b ^ 2 := by
    calc ∑ i, w i * ‖z i‖ ^ 2 ≤ ∑ i, w i * b ^ 2 := by
          gcongr with i
          · exact hw₀ i
          · exact hG _ (hz i)
      _ = b ^ 2 := by rw [← sum_mul, hw, one_mul]
  have hfb : ‖f‖ ^ 2 ≤ b ^ 2 := by
    have h := sum_mul_norm_add_sub_sq hw hf 0
    have h0 : 0 ≤ ∑ i, w i * ‖(0 : E) + (f - z i)‖ ^ 2 :=
      sum_nonneg fun i _ ↦ mul_nonneg (hw₀ i) (sq_nonneg _)
    rw [h, norm_zero] at h0
    linarith
  have hsmul : f - ((k : ℝ) + 1)⁻¹ • ∑ l, z (j l) =
      ((k : ℝ) + 1)⁻¹ • (f + (k • f - ∑ l, z (j l))) := by
    match_scalars <;> field_simp
    ring
  have hbound : ‖f + (k • f - ∑ l, z (j l))‖ ^ 2 ≤ (k + 1) * b ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg ‖f‖)]
  have hk' : ‖((k : ℝ) + 1)⁻¹‖ = ((k : ℝ) + 1)⁻¹ := Real.norm_of_nonneg (inv_pos.2 hk).le
  rw [hsmul, norm_smul, mul_pow, hk']
  refine (le_div_iff₀ hk).2 ?_
  calc ((k : ℝ) + 1)⁻¹ ^ 2 * ‖f + (k • f - ∑ l, z (j l))‖ ^ 2 * (k + 1)
      ≤ ((k : ℝ) + 1)⁻¹ ^ 2 * ((k + 1) * b ^ 2) * (k + 1) := by gcongr
    _ = b ^ 2 := by field_simp

end Sampling

/-- **Covering numbers of the convex hull of finitely many vectors** of norm at most `b`: the
external covering number at the scale `ε` is at most the number of vectors to the power
`⌊b ^ 2 / ε ^ 2⌋`. -/
theorem externalCoveringNumber_convexHull_range_le {κ : Type*} [Fintype κ] {a : κ → E} {b : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ b) {ε : ℝ≥0} (hε : ε ≠ 0) :
    externalCoveringNumber ε (convexHull ℝ (range a)) ≤
      ((Fintype.card κ ^ ⌊b ^ 2 / ε ^ 2⌋₊ : ℕ) : ℕ∞) := by
  classical
  have hε₀ : (0 : ℝ) < ε := by positivity
  let k := ⌊b ^ 2 / (ε : ℝ) ^ 2⌋₊
  refine externalCoveringNumber_le_natCast_iff.2
    ⟨univ.image fun j : Fin k → κ ↦ ((k : ℝ) + 1)⁻¹ • ∑ l, a (j l),
      card_image_le.trans_eq (by simp [k]), fun f hf ↦ ?_⟩
  obtain ⟨g, hg, h⟩ := exists_norm_sub_inv_succ_smul_sum_sq_le (forall_mem_range.2 ha) hf k
  choose j hj using hg
  refine ⟨((k : ℝ) + 1)⁻¹ • ∑ l, a (j l), by simp, ?_⟩
  have hk : b ^ 2 / (k + 1) ≤ (ε : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  simp only [hj]
  refine edist_le_coe.2 (NNReal.coe_le_coe.1 ?_)
  rw [coe_nnDist, dist_eq_norm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε₀.le two_ne_zero).1 (h.trans hk)

/-- **Covering numbers of the absolutely convex hull of finitely many vectors** of norm at most `b`:
the external covering number at the scale `ε` is at most twice the number of vectors to the power
`⌊b ^ 2 / ε ^ 2⌋`. -/
theorem externalCoveringNumber_absConvexHull_range_le {κ : Type*} [Fintype κ] {a : κ → E} {b : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ b) {ε : ℝ≥0} (hε : ε ≠ 0) :
    externalCoveringNumber ε (absConvexHull ℝ (range a)) ≤
      (((2 * Fintype.card κ) ^ ⌊b ^ 2 / ε ^ 2⌋₊ : ℕ) : ℕ∞) := by
  have hrange : range a ∪ -range a = range (Sum.elim a fun i ↦ -a i) := by
    rw [Set.Sum.elim_range]
    congr 1
    ext x
    simp [neg_eq_iff_eq_neg]
  rw [← convexHull_union_neg_eq_absConvexHull, hrange, two_mul, ← Fintype.card_sum]
  exact externalCoveringNumber_convexHull_range_le (Sum.forall.2 ⟨ha, by simpa using ha⟩) hε

/-- The inequality of Cauchy and Schwarz for the rows of a matrix. -/
private theorem sum_sum_abs_mul_le {m p : Type*} [Fintype m] [Fintype p] {a : p → ℝ} {b B : ℝ}
    (hB : 0 ≤ B) (ha : ∑ j, a j ^ 2 ≤ B ^ 2) {W : m → p → ℝ} (hW : ∑ i, √(∑ j, W i j ^ 2) ≤ b) :
    ∑ i, ∑ j, |W i j| * a j ≤ b * B := by
  calc ∑ i, ∑ j, |W i j| * a j ≤ ∑ i, √(∑ j, W i j ^ 2) * B := by
        refine sum_le_sum fun i _ ↦ ?_
        have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun j ↦ |W i j|) a
        simp only [sq_abs] at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hB, ha⟩)
          (Real.sqrt_nonneg _))
    _ ≤ b * B := by rw [← sum_mul]; gcongr

/-- A linear combination is zero if the sum of the bounds for its terms is not positive. -/
private theorem sum_sum_smul_eq_zero {m p : Type*} [Fintype m] [Fintype p] {v : m → p → E}
    {a : p → ℝ} (hv : ∀ i j, ‖v i j‖ ≤ a j) {W : m → p → ℝ}
    (h : Nonempty (m × p) → ∑ i, ∑ j, |W i j| * a j ≤ 0) : ∑ i, ∑ j, W i j • v i j = 0 := by
  have hle (i : m) (j : p) : ‖W i j • v i j‖ ≤ |W i j| * a j := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv i j) (abs_nonneg _)
  rcases isEmpty_or_nonempty (m × p) with hmp | hmp
  · exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ isEmptyElim (i, j)
  · exact norm_le_zero_iff.1 ((norm_sum_le_of_le _ fun i _ ↦
      norm_sum_le_of_le _ fun j _ ↦ hle i j).trans (h hmp))

/-- **Covering numbers of linear combinations with a matrix of coefficients.** Let `‖v i j‖ ≤ a j`
and `∑ j, a j ^ 2 ≤ B ^ 2`. The combinations `∑ i, ∑ j, W i j • v i j` for the matrices `W` whose
rows have Euclidean norms with sum at most `b` have external covering number at most
`(2 * D) ^ ⌊(b * B) ^ 2 / ε ^ 2⌋` at the scale `ε`, where `D ≠ 0` is at least the number of entries
of the matrices. The scale `ε = 0` is allowed if `b = 0`. -/
theorem externalCoveringNumber_sum_smul_le {m p : Type*} [Fintype m] [Fintype p] {v : m → p → E}
    {a : p → ℝ} (hv : ∀ i j, ‖v i j‖ ≤ a j) {b B : ℝ} (hB : 0 ≤ B) (ha : ∑ j, a j ^ 2 ≤ B ^ 2)
    {D : ℕ} (hD : D ≠ 0) (hcard : Fintype.card m * Fintype.card p ≤ D) {ε : ℝ≥0}
    (hε : ε = 0 → b = 0) :
    externalCoveringNumber ε ((fun W : m → p → ℝ ↦ ∑ i, ∑ j, W i j • v i j) ''
      {W | ∑ i, √(∑ j, W i j ^ 2) ≤ b}) ≤ (((2 * D) ^ ⌊(b * B) ^ 2 / ε ^ 2⌋₊ : ℕ) : ℕ∞) := by
  have ha₀ (i : m) (j : p) : 0 ≤ a j := (norm_nonneg _).trans (hv i j)
  by_cases hpos : 0 < b * B ∧ Nonempty (m × p)
  · obtain ⟨hpos, hne⟩ := hpos
    have hε' : ε ≠ 0 := fun h ↦ by simp [hε h] at hpos
    let u (q : m × p) : E := (b * B / a q.2) • v q.1 q.2
    have hu (q : m × p) : ‖u q‖ ≤ b * B := by
      rcases (ha₀ q.1 q.2).eq_or_lt with h | h
      · simpa [u, ← h] using hpos.le
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h]
        exact mul_le_mul_of_nonneg_left (hv _ _) hpos.le
    refine (externalCoveringNumber_mono_set ?_).trans
      ((externalCoveringNumber_absConvexHull_range_le hu hε').trans ?_)
    · rintro _ ⟨W, hW, rfl⟩
      have hsum : ∑ i, ∑ j, W i j • v i j =
          ∑ q : m × p, (W q.1 q.2 * a q.2 / (b * B)) • u q := by
        rw [← univ_product_univ, sum_product]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        rcases (ha₀ i j).eq_or_lt with h | h
        · have : v i j = 0 := norm_le_zero_iff.1 ((hv i j).trans_eq h.symm)
          simp [u, this]
        · rw [smul_smul]
          have hb : b ≠ 0 := left_ne_zero_of_mul hpos.ne'
          have hB' : B ≠ 0 := right_ne_zero_of_mul hpos.ne'
          congr 1
          field_simp
      simp only [hsum]
      refine absConvex_absConvexHull.sum_smul_mem ((range_nonempty u).mono
        subset_absConvexHull) ?_ fun q _ ↦ subset_absConvexHull (mem_range_self q)
      have habs (q : m × p) : |a q.2| = a q.2 := abs_of_nonneg (ha₀ q.1 q.2)
      simp only [abs_div, abs_mul, abs_of_pos hpos, habs, ← sum_div]
      rw [div_le_one hpos, ← univ_product_univ, sum_product]
      exact sum_sum_abs_mul_le hB ha hW
    · rw [Fintype.card_prod]
      exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hcard) _
  · refine (externalCoveringNumber_mono_set (B := {0}) ?_).trans
      ((externalCoveringNumber_le_encard_self _).trans ?_)
    · rintro _ ⟨W, hW, rfl⟩
      exact sum_sum_smul_eq_zero hv fun hne ↦ (sum_sum_abs_mul_le hB ha hW).trans
        (not_lt.1 fun h ↦ hpos ⟨h, hne⟩)
    · rw [encard_singleton]
      exact_mod_cast Nat.one_le_pow _ _ (by positivity)

end TauCeti
