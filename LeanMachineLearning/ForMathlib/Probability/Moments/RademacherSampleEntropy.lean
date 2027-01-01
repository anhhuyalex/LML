/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Statistics.Learning.Rademacher.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Rademacher sums over a class of vectors and its entropy integral

Let `v t`, `t ∈ T`, be vectors in `ℝⁿ`, for example the values of functions at `n` sample points,
and let the class have for each `ε` a net of at most `exp (H ε)` vectors in the normalized distance
`(n⁻¹ ∑ i, (v t i - v s i) ²) ^ (1 / 2)`. Then the average of `⨆ t, |∑ i, σ i v t i|` over all signs
is at most `9 √n` times the entropy integral `∫ √(log 3 + H ε) dε`, and the integral stops at the
radius of the class. The absolute value replaces the class by the vectors `± v t` and `0`, so it
costs a factor `3` for the covering numbers.

## Main results

* `ProbabilityTheory.average_iSup_abs_sum_labelSign_mul_le_lintegral`: the bound by the entropy
  integral.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 7.18 and
  Problem 7.11.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 13.1.
-/

public section

open Finset MeasureTheory Real TauCeti
open scoped ENNReal

namespace ProbabilityTheory

variable {T ι : Type*} [Fintype ι] {v : T → ι → ℝ}

/-- A vector, scaled by `√n`. -/
local notation "scaled" => fun (w : ι → ℝ) =>
  (WithLp.toLp 2 fun i => w i / √(Fintype.card ι) : EuclideanSpace ℝ ι)

private lemma dist_scaled_sq (w w' : ι → ℝ) :
    dist (scaled w) (scaled w') ^ 2 = (∑ i, (w i - w' i) ^ 2) / Fintype.card ι := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, div_sub_div_same, div_pow, sq_sqrt (Nat.cast_nonneg _)]

/-- The covering numbers of the class together with its negatives and `0`. -/
private lemma externalCoveringNumber_scaled_le [Nonempty T] {ε L : ℝ} (hε : 0 < ε)
    (h : ∃ G : Finset T, log #G ≤ L ∧
      ∀ t, ∃ s ∈ G, (∑ i, (v t i - v s i) ^ 2) / Fintype.card ι ≤ ε ^ 2) :
    ∃ m : ℕ, 0 < m ∧ log m ≤ log 3 + L ∧
      Metric.externalCoveringNumber ε.toNNReal
        (insert 0 (Set.range (fun t => scaled (v t)) ∪ Set.range fun t => -scaled (v t))) ≤ m := by
  classical
  obtain ⟨G, hcard, hcov⟩ := h
  have hG0 : 0 < #G := by
    obtain ⟨s, hs, -⟩ := hcov (Classical.arbitrary T)
    exact card_pos.2 ⟨s, hs⟩
  set C : Finset (EuclideanSpace ℝ ι) := insert 0 (G.image (fun s => scaled (v s)) ∪
    G.image fun s => -scaled (v s)) with hC
  refine ⟨#C, card_pos.2 (insert_nonempty _ _), ?_, ?_⟩
  · have hC3 : #C ≤ 3 * #G := by
      refine (card_insert_le _ _).trans ?_
      have := (card_union_le (G.image fun s => scaled (v s))
        (G.image fun s => -scaled (v s))).trans (add_le_add card_image_le card_image_le)
      omega
    have h := log_le_log (by exact_mod_cast card_pos.2 (insert_nonempty _ _))
      (show (#C : ℝ) ≤ 3 * #G by exact_mod_cast hC3)
    rw [log_mul three_ne_zero (by exact_mod_cast hG0.ne')] at h
    linarith only [h, hcard]
  refine le_of_le_of_eq (Metric.IsCover.externalCoveringNumber_le_encard
    (C := (C : Set (EuclideanSpace ℝ ι))) fun w hw => ?_) (Set.encard_coe_eq_coe_finsetCard C)
  have hclose {s t : T} (h : (∑ i, (v t i - v s i) ^ 2) / Fintype.card ι ≤ ε ^ 2) :
      edist (scaled (v t)) (scaled (v s)) ≤ ε.toNNReal := by
    rw [edist_dist, ← ENNReal.ofReal, ENNReal.ofReal_le_ofReal_iff hε.le]
    exact le_of_sq_le_sq ((dist_scaled_sq _ _).trans_le h) hε.le
  rcases hw with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨0, by simp [hC], by simp⟩
  all_goals obtain ⟨s, hs, h⟩ := hcov t
  · exact ⟨_, mem_coe.2 (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hs))), hclose h⟩
  exact ⟨_, mem_coe.2 (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hs))),
    (edist_neg_neg _ _).trans_le (hclose h)⟩

/-- Past the radius of the class, one point covers it. -/
private lemma externalCoveringNumber_scaled_le_one {r : ℝ} (hr : 0 ≤ r)
    (hvr : ∀ t, (∑ i, v t i ^ 2) / Fintype.card ι ≤ r ^ 2) {ε : ℝ} (hε : r ≤ ε) :
    Metric.externalCoveringNumber ε.toNNReal
      (insert 0 (Set.range (fun t => scaled (v t)) ∪ Set.range fun t => -scaled (v t))) ≤
        (1 : ℕ) := by
  have hnorm (t : T) : ‖scaled (v t)‖ ≤ r := by
    refine le_of_sq_le_sq ?_ hr
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [div_pow, sq_sqrt (Nat.cast_nonneg _), ← sum_div] using hvr t
  refine (Metric.externalCoveringNumber_le_one_of_subset_closedEBall (x := 0)
    fun w hw => ?_).trans_eq Nat.cast_one.symm
  rw [Metric.mem_closedEBall, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hε)
  rcases hw with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simpa using hr
  · exact hnorm t
  exact (norm_neg _).trans_le (hnorm t)

/-- The largest absolute value of a signed sum is the supremum of a linear form over the scaled
vectors, their negatives and `0`. -/
private lemma ofReal_iSup_abs_sum_labelSign_le [Nonempty ι] [Nonempty T] (σ : ι → Bool) :
    ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * v t i|) ≤ ENNReal.ofReal √(Fintype.card ι) *
      ⨆ w ∈ (insert 0 (Set.range (fun t => scaled (v t)) ∪ Set.range fun t => -scaled (v t))),
        ENNReal.ofReal (∑ i, labelSign (σ i) * (w i - (0 : EuclideanSpace ℝ ι) i)) := by
  set s : Set (EuclideanSpace ℝ ι) :=
    insert 0 (Set.range (fun t => scaled (v t)) ∪ Set.range fun t => -scaled (v t))
  set B := ENNReal.ofReal √(Fintype.card ι) *
    ⨆ w ∈ s, ENNReal.ofReal (∑ i, labelSign (σ i) * (w i - (0 : EuclideanSpace ℝ ι) i))
  rcases eq_or_ne B ⊤ with hB | hB
  · simp [hB]
  refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun t => ?_)
  have hn : (0 : ℝ) < √(Fintype.card ι) := sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine (ENNReal.ofReal_le_iff_le_toReal hB).1 ?_
  have hle (w : EuclideanSpace ℝ ι) (hw : w ∈ s) : ENNReal.ofReal
      (√(Fintype.card ι) * ∑ i, labelSign (σ i) * w i) ≤ B := by
    rw [ENNReal.ofReal_mul hn.le]
    refine mul_le_mul_right (le_trans (le_of_eq ?_) (le_iSup₂ w hw)) _
    simp
  have heq : ∑ i, labelSign (σ i) * v t i =
      √(Fintype.card ι) * ∑ i, labelSign (σ i) * scaled (v t) i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by field_simp
  rcases abs_cases (∑ i, labelSign (σ i) * v t i) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, heq]
    exact hle _ (Set.mem_insert_of_mem _ (Or.inl ⟨t, rfl⟩))
  rw [h, heq, ← mul_neg, ← sum_neg_distrib]
  refine le_of_eq_of_le ?_ (hle _ (Set.mem_insert_of_mem _ (Or.inr ⟨t, rfl⟩)))
  simp only [PiLp.neg_apply, mul_neg]

/-- **Rademacher sums and the entropy integral of a class of vectors.** Let `v t`, `t ∈ T`, be
countably many vectors with `n⁻¹ ∑ i, v t i ² ≤ r ²`. For each `ε ∈ (0, r)` let at most `exp (H ε)`
of them form an `ε`-net in the normalized Euclidean distance. Then the average of
`⨆ t, |∑ i, σ i v t i|` over all signs is at most `9 √n ∫₀ʳ √(log 3 + H ε) dε`. -/
theorem average_iSup_abs_sum_labelSign_mul_le_lintegral [DecidableEq ι] [Nonempty ι] [Countable T]
    [Nonempty T] {r : ℝ} (hr : 0 ≤ r) (hvr : ∀ t, (∑ i, v t i ^ 2) / Fintype.card ι ≤ r ^ 2)
    {H : ℝ → ℝ} (hnet : ∀ ε ∈ Set.Ioo 0 r, ∃ G : Finset T, log #G ≤ H ε ∧
      ∀ t, ∃ s ∈ G, (∑ i, (v t i - v s i) ^ 2) / Fintype.card ι ≤ ε ^ 2) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * v t i|) ≤
      ENNReal.ofReal √(Fintype.card ι) *
        (9 * ∫⁻ ε in Set.Ioo (0 : ℝ) r, ENNReal.ofReal √(log 3 + H ε)) := by
  have hsc : (insert 0 (Set.range (fun t => scaled (v t)) ∪
      Set.range fun t => -scaled (v t))).Countable :=
    ((Set.countable_range _).union (Set.countable_range _)).insert _
  refine (mul_le_mul_right (sum_le_sum fun σ _ => ofReal_iSup_abs_sum_labelSign_le σ) _).trans ?_
  rw [← mul_sum, mul_left_comm]
  refine mul_le_mul_right ((sum_iSup_labelSign_le_lintegral_coveringNumber hsc
    (Set.mem_insert _ _)).trans (mul_le_mul_right ?_ _)) _
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono (Set.indicator_le' (fun ε hε0 => ?_) fun _ _ => zero_le)
  by_cases hε1 : ε < r
  · rw [Set.indicator_of_mem (show ε ∈ Set.Ioo (0 : ℝ) r from ⟨hε0, hε1⟩)]
    obtain ⟨m, hm0, hlog, hN⟩ := externalCoveringNumber_scaled_le hε0 (hnet ε ⟨hε0, hε1⟩)
    exact Metric.log_rpow_le_ofReal_sqrt hN hm0 hlog
  refine (Metric.log_rpow_le_ofReal_sqrt (L := 0) (externalCoveringNumber_scaled_le_one hr hvr
    (not_lt.1 hε1)) one_pos (by simp)).trans ?_
  simp

end ProbabilityTheory
