/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.InformationTheory.Hamming.Ball
import TauCeti.InformationTheory.Coding.Bounds.GilbertVarshamov
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Covering numbers of the sets with at most `d` elements

The class of the sets with at most `d` elements in an infinite space has VC dimension `d`. For
every `0 < δ ≤ 1` and every `ε > 0` there is a uniform measure on finitely many points for which
each `ε`-net of this class in `L²(μ)` has at least `(√δ / (4 ε)) ^ ((2 - δ) d)` elements. So the
exponent `2 + δ` in the upper bound `Set.exists_finset_cover_of_vcDimSet_le` cannot be
replaced by a number smaller than `2`.

The measure is uniform on a rectangle with `d` columns of `n ≈ δ / (2 ε²)` points. The sets which
contain one point of each column are the words of length `d` over an alphabet of `n` letters, and
the measure of the symmetric difference is `2 / (d n)` times the Hamming distance. The
Gilbert–Varshamov bound gives many words whose pairwise distances are larger than `δ d / 2`.

## Main results

* `Set.vcDimSet_setOf_encard_le`: the VC dimension.
* `Nat.hammingBallVolume_le_two_pow_mul_pow`: the volume of a Hamming ball.
* `Set.exists_isProbabilityMeasure_rpow_le_card_of_cover`: the lower bound for covering numbers.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.6(d).
-/

public section

open Finset MeasureTheory ProbabilityTheory Real

/-- The sets with at most `d` elements of a space with at least `d` points have VC dimension `d`. -/
theorem Set.vcDimSet_setOf_encard_le {X : Type*} {d : ℕ} (hd : (d : ℕ∞) ≤ ENat.card X) :
    {s : Set X | s.encard ≤ d}.vcDimSet = d := by
  refine le_antisymm (vcDimSet_le_iff.2 fun I hI ↦ ?_) ?_
  · obtain ⟨A, hA, h⟩ := hI I Finset.Subset.rfl
    rw [← encard_coe_eq_coe_finsetCard]
    exact (encard_le_encard fun x hx ↦ (h x hx).2 hx).trans hA
  · obtain ⟨s, -, hs⟩ := exists_subset_encard_eq (hd.trans_eq (encard_univ X).symm)
    lift s to Finset X using finite_of_encard_eq_coe hs
    rw [encard_coe_eq_coe_finsetCard] at hs
    refine hs ▸ card_le_vcDimSet fun u hu ↦ ⟨u, ?_, fun x _ ↦ Iff.rfl⟩
    exact (encard_le_encard (Finset.coe_subset.2 hu)).trans_eq (encard_coe_eq_coe_finsetCard s)

/-- **The volume of a Hamming ball** of radius `t ≤ n`, in the words of length `n` over an alphabet
of `q ≥ 1` letters, is at most `2 ^ n q ^ t`. -/
theorem Nat.hammingBallVolume_le_two_pow_mul_pow {q n t : ℕ} (hq : 1 ≤ q) (ht : t ≤ n) :
    q.hammingBallVolume n t ≤ 2 ^ n * q ^ t := by
  rw [hammingBallVolume_def, ← sum_range_choose, sum_mul]
  refine (sum_le_sum fun i hi ↦ ?_).trans
    (sum_le_sum_of_subset (range_subset_range.2 (Nat.succ_le_succ ht)))
  refine Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.sub_le q 1) i).trans
    (Nat.pow_le_pow_right hq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

namespace Set

/-- Two words `w` and `w'` differ in the letter of one of them at `hammingDist w w'` positions, and
each such position gives two elements of the symmetric difference of their graphs. -/
private lemma card_filter_xor_eq_two_mul_hammingDist {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (w w' : ι → α) :
    #{p : ι × α | Xor (p.2 = w p.1) (p.2 = w' p.1)} = 2 * hammingDist w w' := by
  simp only [card_filter, Fintype.sum_prod_type, hammingDist, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← card_filter]
  by_cases h : w i = w' i
  · simp [h]
  · have : ({a | Xor (a = w i) (a = w' i)} : Finset α) = {w i, w' i} := by
      ext a
      simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        xor_def]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact .inl ⟨rfl, h⟩
        · exact .inr ⟨rfl, Ne.symm h⟩
    rw [this, card_pair h, ite_eq_left h, mul_one]

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Many separated sets of `d` elements.** On an infinite space, for `k ≤ d` and `n ≥ 1`, there
is a probability measure for which at least `n ^ d / (2 ^ d n ^ k)` sets of at most `d` elements
have symmetric differences of measure at least `2 (k + 1) / (d n)`. -/
private lemma exists_separated_encard_le [Infinite X] {d n k : ℕ} (hd : d ≠ 0) (hn : n ≠ 0)
    (hk : k ≤ d) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∃ (W : Finset (Fin d → Fin n))
      (A : (Fin d → Fin n) → Set X), (∀ w, (A w).encard ≤ d) ∧ n ^ d ≤ #W * (2 ^ d * n ^ k) ∧
        ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          2 * (k + 1) / (d * n : ℝ) ≤ μ.real (symmDiff (A w) (A w')) := by
  classical
  have : NeZero d := ⟨hd⟩
  have : NeZero n := ⟨hn⟩
  let e : Fin d × Fin n ↪ X := Fintype.equivFin (Fin d × Fin n) |>.toEmbedding.trans
    (Fin.valEmbedding.trans (_root_.Infinite.natEmbedding X))
  let A (w : Fin d → Fin n) : Set X := range fun i ↦ e (i, w i)
  have hA (w) : (A w).Finite := finite_range _
  have hmem (w) (p : Fin d × Fin n) : e p ∈ A w ↔ p.2 = w p.1 := by
    constructor
    · rintro ⟨i, hi⟩
      rw [← e.injective hi]
    · exact fun h ↦ ⟨p.1, congrArg e (Prod.ext rfl h.symm)⟩
  obtain ⟨W, hW, hsep⟩ := TauCeti.exists_card_mul_hammingBallVolume_ge (ι := Fin d) (α := Fin n) k
  rw [Fintype.card_fin, Fintype.card_fin] at hW
  refine ⟨(uniformOn ((Finset.univ : Finset (Fin d × Fin n)) : Set (Fin d × Fin n))).map e, ?_,
    W, A, fun w ↦ ?_, hW.trans (Nat.mul_le_mul_left _
      (Nat.hammingBallVolume_le_two_pow_mul_pow (Nat.one_le_iff_ne_zero.2 hn) hk)),
    fun w hw w' hw' hne ↦ ?_⟩
  · rw [coe_univ]
    infer_instance
  · refine (congrArg encard image_univ.symm).trans_le ((encard_image_le _ _).trans_eq ?_)
    simp
  · rw [Finset.measureReal_map_uniformOn_finset_apply _ _
      ((hA w).measurableSet.symmDiff (hA w').measurableSet)]
    have h1 : (Finset.univ.filter fun p : Fin d × Fin n ↦ e p ∈ symmDiff (A w) (A w')) =
        Finset.univ.filter fun p ↦ Xor (p.2 = w p.1) (p.2 = w' p.1) :=
      filter_congr fun p _ ↦ by simp only [mem_symmDiff, hmem, xor_def]
    rw [h1, card_filter_xor_eq_two_mul_hammingDist]
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    gcongr
    exact_mod_cast hsep w hw w' hw' hne

/-- The arithmetic of the lower bound: with `n = ⌊δ / (2 ε²)⌋` letters and separation at
`k ≤ δ d / 2` positions, the number of separated words is at least `(√δ / (4 ε)) ^ ((2 - δ) d)`. -/
private lemma rpow_le_of_pow_le_mul {ε δ : ℝ} {d n k m : ℕ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hn : δ / (4 * ε ^ 2) ≤ n) (hn1 : 1 ≤ n) (hk : (k : ℝ) ≤ δ / 2 * d)
    (h : n ^ d ≤ m * (2 ^ d * n ^ k)) : (√δ / (4 * ε)) ^ ((2 - δ) * d) ≤ m := by
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (√δ / (4 * ε)) ^ ((2 - δ) * d) = (δ / (16 * ε ^ 2)) ^ ((1 - δ / 2) * d) := by
    have h3 : (2 - δ) * d = 2 * ((1 - δ / 2) * d) := by ring
    rw [h3, rpow_mul (by positivity), rpow_two]
    simp only [div_pow, sq_sqrt hδ.le]
    norm_num [mul_pow]
  have h2 : (δ / (16 * ε ^ 2)) ^ ((1 - δ / 2) * d) * 2 ^ d ≤ (n : ℝ) ^ ((1 - δ / 2) * d) := by
    have h4 : (2 : ℝ) ^ d ≤ 4 ^ ((1 - δ / 2) * d) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two, ← rpow_natCast]
      refine rpow_le_rpow_of_exponent_le one_le_two ?_
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc _ ≤ (δ / (16 * ε ^ 2)) ^ ((1 - δ / 2) * d) * 4 ^ ((1 - δ / 2) * d) := by gcongr
      _ = (δ / (4 * ε ^ 2)) ^ ((1 - δ / 2) * d) := by
        rw [← mul_rpow (by positivity) (by norm_num)]
        congr 1
        field_simp
        norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) hn (by
        have : 0 ≤ 1 - δ / 2 := by linarith
        positivity)
  have h3 : (n : ℝ) ^ ((1 - δ / 2) * d) * n ^ k ≤ n ^ d := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_add hn0]
    exact rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have h' : (n : ℝ) ^ d ≤ m * (2 ^ d * n ^ k) := by exact_mod_cast h
  rw [h1]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ d * n ^ k)
  calc _ = (δ / (16 * ε ^ 2)) ^ ((1 - δ / 2) * d) * 2 ^ d * n ^ k := by ring
    _ ≤ (n : ℝ) ^ ((1 - δ / 2) * d) * n ^ k := by gcongr
    _ ≤ _ := h3.trans h'

/-- **The exponent `2 d` for the covering numbers of VC classes is optimal** (van Handel,
Problem 7.6(d)). On an infinite space, for all `0 < δ ≤ 1` and `ε > 0` there is a probability
measure `μ` such that every `ε`-net in `L²(μ)` for the sets of at most `d` elements has at least
`(√δ / (4 ε)) ^ ((2 - δ) d)` elements. The elements of the net can be any sets. -/
theorem exists_isProbabilityMeasure_rpow_le_card_of_cover [Infinite X] (d : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ T : Finset (Set X),
      (∀ s : Set X, s.encard ≤ d → ∃ t ∈ T, μ.real (symmDiff s t) ≤ ε ^ 2) →
        (√δ / (4 * ε)) ^ ((2 - δ) * d) ≤ #T := by
  -- a net is not empty, so the bound holds if its left side is at most `1`
  have hT1 {μ : Measure X} {T : Finset (Set X)}
      (hT : ∀ s : Set X, s.encard ≤ d → ∃ t ∈ T, μ.real (symmDiff s t) ≤ ε ^ 2) :
      (1 : ℝ) ≤ #T := by
    obtain ⟨t, ht, -⟩ := hT ∅ (by simp)
    exact_mod_cast card_pos.2 ⟨t, ht⟩
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨Measure.dirac (Classical.arbitrary X), inferInstance, fun T hT ↦ by simpa using hT1 hT⟩
  rcases le_or_gt (√δ / (4 * ε)) 1 with h1 | h1
  · refine ⟨Measure.dirac (Classical.arbitrary X), inferInstance, fun T hT ↦ le_trans ?_ (hT1 hT)⟩
    exact rpow_le_one (by positivity) h1 (mul_nonneg (by linarith) (Nat.cast_nonneg d))
  have hx : 1 ≤ δ / (2 * ε ^ 2) := by
    rw [one_lt_div (by positivity)] at h1
    have := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [sq_sqrt hδ.le] at this
    rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg ε]
  let n := ⌊δ / (2 * ε ^ 2)⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnle : (n : ℝ) ≤ δ / (2 * ε ^ 2) := Nat.floor_le (by positivity)
  have hnge : δ / (4 * ε ^ 2) ≤ n := by
    have h2 := Nat.lt_floor_add_one (δ / (2 * ε ^ 2))
    have h3 : δ / (4 * ε ^ 2) = δ / (2 * ε ^ 2) / 2 := by field_simp; norm_num
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [h3]
    linarith
  have hd0 : (0 : ℝ) < d := by positivity
  have hkle : (⌊δ / 2 * d⌋₊ : ℝ) ≤ δ / 2 * d := Nat.floor_le (by positivity)
  obtain ⟨μ, hμ, W, A, hA, hW, hsep⟩ := exists_separated_encard_le (X := X) (k := ⌊δ / 2 * d⌋₊)
    hd (Nat.one_le_iff_ne_zero.1 hn1) (Nat.cast_le.1 (hkle.trans (by nlinarith)))
  refine ⟨μ, hμ, fun T hT ↦ (rpow_le_of_pow_le_mul hε hδ hδ1 hnge hn1 hkle hW).trans
    (Nat.cast_le.2 ?_)⟩
  choose! t htT ht using hT
  refine card_le_card_of_injOn (fun w ↦ t (A w)) (fun w _ ↦ htT _ (hA w)) fun w hw w' hw' hww ↦ ?_
  by_contra hne
  have h2 := measureReal_symmDiff_le (μ := μ) (s := A w) (t := t (A w)) (A w')
  have h3 := ht _ (hA w')
  rw [show t (A w') = t (A w) from hww.symm, symmDiff_comm] at h3
  have h4 : 2 * ε ^ 2 < 2 * (⌊δ / 2 * d⌋₊ + 1) / (d * n : ℝ) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [lt_div_iff₀ (by positivity)]
    have h5 := Nat.lt_floor_add_one (δ / 2 * d)
    have h6 : 2 * ε ^ 2 * n ≤ δ := by
      rw [le_div_iff₀ (by positivity)] at hnle
      linarith
    nlinarith
  linarith [hsep w hw w' hw' hne, ht _ (hA w)]

end Set
