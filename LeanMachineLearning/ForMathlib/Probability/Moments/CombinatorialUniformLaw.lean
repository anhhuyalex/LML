/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGeneralization
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralCoveringExponent
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import LeanMachineLearning.ForMathlib.Topology.Order.CountableSubfamilySup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import TauCeti.Statistics.Learning.Rademacher.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization

/-!
# Uniform laws of large numbers from the combinatorial dimension

For `n` independent points of law `μ` and a countable class of functions bounded by `1`, the
expected largest deviation of a sample sum from its mean is at most `18 √n` times an entropy
integral in which the covering numbers are replaced by the combinatorial dimension. For a class of
sets of VC dimension `d` this is the optimal rate `√((d + 1) / n)`.

The proof symmetrizes, applies Dudley's entropy integral to the Rademacher sums on the sample, and
bounds the covering numbers under the empirical measure.

## Main results

* `ProbabilityTheory.lintegral_iSup_abs_sum_sub_integral_le_of_shatters`: the bound for a class of
  functions.
* `ProbabilityTheory.integrable_iSup_abs_average_indicator_sub`: the largest deviation of the
  empirical frequencies of a countable class of sets is integrable.
* `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le`: the uniform law for a class of
  sets of finite VC dimension.
* `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le_of_measureReal_le`: a smaller
  bound for a class of sets of small probability.
* `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq`: the bound of
  the order `σ √((d + 1) log (1 / σ) / n)` for sets of probability at most `σ²`, if `σ` is not too
  small.
* `ProbabilityTheory.empiricalRademacherComplexity_le_of_shatters` and
  `ProbabilityTheory.empiricalRademacherComplexity_indicator_le`: the same bounds for the
  empirical Rademacher complexity on any sample.
* `ProbabilityTheory.vcDimSet_singleton_and_integral_abs_sub`: a single set has VC dimension `0`
  and a positive expected deviation, so the rate cannot be `√(d / n)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 7.18.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.7.
-/

public section

open Finset MeasureTheory Real TauCeti TauCeti.Probability FunctionClass
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {X T ι : Type*} [Fintype ι] {f : T → X → ℝ} {d : ℝ → ℕ}

/-- The vector of values of a function on a sample, scaled by `√n`: its Euclidean distance is the
`L²` distance of the empirical measure. -/
local notation "sampleVec" => fun (z : ι → X) (g : X → ℝ) =>
  (WithLp.toLp 2 fun i => g (z i) / √(Fintype.card ι) : EuclideanSpace ℝ ι)

private lemma dist_sampleVec_sq (z : ι → X) (g h : X → ℝ) :
    dist (sampleVec z g) (sampleVec z h) ^ 2 =
      (∑ i, (g (z i) - h (z i)) ^ 2) / Fintype.card ι := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, div_sub_div_same, div_pow, sq_sqrt (Nat.cast_nonneg _)]

/-- An `ε`-net of the class under the empirical measure gives a net of the sample vectors. -/
private lemma exists_finset_sampleVec_net [Nonempty ι] {F : Set (X → ℝ)} (z : ι → X)
    (hb : ∀ g ∈ F, ∀ x, |g x| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) {k : ℕ}
    (hd : ∀ I : Finset X, Shatters F (ε / 34) I → #I ≤ k) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧ log #G ≤ 60 * k * log (4 / ε) ∧
      ∀ g ∈ F, ∃ h ∈ G, dist (sampleVec z g) (sampleVec z h) < ε := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨G, hG, hcard, hcov⟩ := exists_finset_cover_sample_of_shatters_card_le z le_rfl hε hε2
    (fun g hg i => hb g hg (z i)) hd
  refine ⟨G, hG, hcard.trans_eq (by ring), fun g hg => ?_⟩
  obtain ⟨h, hhG, hlt⟩ := hcov g hg
  refine ⟨h, hhG, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [dist_sampleVec_sq, div_lt_iff₀' hn]
  simpa only [rpow_two, sq_abs] using hlt

/-- The vectors of the class and their negatives, together with `0`. -/
private lemma externalCoveringNumber_sampleVec_le [Nonempty ι] [Nonempty T] (z : ι → X)
    (hb : ∀ t x, |f t x| ≤ 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hd : ∀ I : Finset X, Shatters (Set.range f) (ε / 34) I → #I ≤ k) :
    ∃ m : ℕ, 0 < m ∧ log m ≤ log 3 + 60 * k * log (4 / ε) ∧
      Metric.externalCoveringNumber ε.toNNReal
        (insert 0 (Set.range (fun t => sampleVec z (f t)) ∪
          Set.range fun t => -sampleVec z (f t))) ≤ m := by
  obtain ⟨G, hG, hcard, hcov⟩ := exists_finset_sampleVec_net (F := Set.range f) z
    (Set.forall_mem_range.2 hb) hε.1 (by linarith only [hε.2]) hd
  have hG0 : 0 < #G := by
    obtain ⟨h, hh, -⟩ := hcov _ (Set.mem_range_self (Classical.arbitrary T))
    exact card_pos.2 ⟨h, hh⟩
  set C : Finset (EuclideanSpace ℝ ι) := insert 0 (G.image (fun g => sampleVec z g) ∪
    G.image fun g => -sampleVec z g) with hC
  refine ⟨#C, card_pos.2 (insert_nonempty _ _), ?_, ?_⟩
  · have hC3 : #C ≤ 3 * #G := by
      refine (card_insert_le _ _).trans ?_
      have := (card_union_le (G.image (fun g => sampleVec z g))
        (G.image fun g => -sampleVec z g)).trans (add_le_add card_image_le card_image_le)
      omega
    have h := log_le_log (by exact_mod_cast card_pos.2 (insert_nonempty _ _))
      (show (#C : ℝ) ≤ 3 * #G by exact_mod_cast hC3)
    rw [log_mul three_ne_zero (by exact_mod_cast hG0.ne')] at h
    linarith only [h, hcard]
  refine le_of_le_of_eq (Metric.IsCover.externalCoveringNumber_le_encard
    (C := (C : Set (EuclideanSpace ℝ ι))) fun v hv => ?_) (Set.encard_coe_eq_coe_finsetCard C)
  have hclose {a b : EuclideanSpace ℝ ι} (h : dist a b < ε) : edist a b ≤ ε.toNNReal := by
    rw [edist_dist, ← ENNReal.ofReal, ENNReal.ofReal_le_ofReal_iff hε.1.le]
    exact h.le
  rcases hv with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨0, by simp [hC], by simp⟩
  all_goals obtain ⟨g, hg, h⟩ := hcov _ (Set.mem_range_self t)
  · exact ⟨_, mem_coe.2 (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hg))), hclose h⟩
  exact ⟨_, mem_coe.2 (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hg))),
    hclose (by rwa [dist_neg_neg])⟩

/-- Past the radius of the class under the empirical measure, one point covers the sample
vectors. -/
private lemma externalCoveringNumber_sampleVec_le_one (z : ι → X) {r : ℝ} (hr : 0 ≤ r)
    (hfr : ∀ t, (∑ i, f t (z i) ^ 2) / Fintype.card ι ≤ r ^ 2) {ε : ℝ} (hε : r ≤ ε) :
    Metric.externalCoveringNumber ε.toNNReal
      (insert 0 (Set.range (fun t => sampleVec z (f t)) ∪
        Set.range fun t => -sampleVec z (f t))) ≤ (1 : ℕ) := by
  have hnorm (t : T) : ‖sampleVec z (f t)‖ ≤ r := by
    refine le_of_sq_le_sq ?_ hr
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [div_pow, sq_sqrt (Nat.cast_nonneg _), ← sum_div] using hfr t
  refine (Metric.externalCoveringNumber_le_one_of_subset_closedEBall (x := 0)
    fun v hv => ?_).trans_eq Nat.cast_one.symm
  rw [Metric.mem_closedEBall, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hε)
  rcases hv with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simpa using hr
  · exact hnorm t
  exact (norm_neg _).trans_le (hnorm t)

/-- The Rademacher sums on a fixed sample, bounded by the entropy integral of the dimension up to
the radius of the class under the empirical measure. -/
private lemma sum_iSup_abs_sum_labelSign_le [DecidableEq ι] [Nonempty ι] [Countable T]
    [Nonempty T] (z : ι → X) (hb : ∀ t x, |f t x| ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hfr : ∀ t, (∑ i, f t (z i) ^ 2) / Fintype.card ι ≤ r ^ 2)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * f t (z i)|) ≤
      ENNReal.ofReal √(Fintype.card ι) * (9 * ∫⁻ ε in Set.Ioo (0 : ℝ) r,
        ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε))) := by
  set s : Set (EuclideanSpace ℝ ι) := insert 0 (Set.range (fun t => sampleVec z (f t)) ∪
    Set.range fun t => -sampleVec z (f t)) with hs
  have hsc : s.Countable := ((Set.countable_range _).union (Set.countable_range _)).insert _
  have hsum (σ : ι → Bool) : ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * f t (z i)|) ≤
      ENNReal.ofReal √(Fintype.card ι) *
        ⨆ v ∈ s, ENNReal.ofReal (∑ i, labelSign (σ i) * (v i - (0 : EuclideanSpace ℝ ι) i)) := by
    set B := ENNReal.ofReal √(Fintype.card ι) *
      ⨆ v ∈ s, ENNReal.ofReal (∑ i, labelSign (σ i) * (v i - (0 : EuclideanSpace ℝ ι) i))
    rcases eq_or_ne B ⊤ with hB | hB
    · simp [hB]
    refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun t => ?_)
    have hn : (0 : ℝ) < √(Fintype.card ι) := sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
    refine (ENNReal.ofReal_le_iff_le_toReal hB).1 ?_
    have hle (v : EuclideanSpace ℝ ι) (hv : v ∈ s) : ENNReal.ofReal
        (√(Fintype.card ι) * ∑ i, labelSign (σ i) * v i) ≤ B := by
      rw [ENNReal.ofReal_mul hn.le]
      refine mul_le_mul_right (le_trans (le_of_eq ?_) (le_iSup₂ v hv)) _
      simp
    have heq : ∑ i, labelSign (σ i) * f t (z i) =
        √(Fintype.card ι) * ∑ i, labelSign (σ i) * sampleVec z (f t) i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by field_simp
    rcases abs_cases (∑ i, labelSign (σ i) * f t (z i)) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, heq]
      exact hle _ (Set.mem_insert_of_mem _ (Or.inl ⟨t, rfl⟩))
    rw [h, heq, ← mul_neg, ← sum_neg_distrib]
    refine le_of_eq_of_le ?_ (hle _ (Set.mem_insert_of_mem _ (Or.inr ⟨t, rfl⟩)))
    simp only [PiLp.neg_apply, mul_neg]
  refine (mul_le_mul_right (sum_le_sum fun σ _ => hsum σ) _).trans ?_
  rw [← mul_sum, mul_left_comm]
  refine mul_le_mul_right ((sum_iSup_labelSign_le_lintegral_coveringNumber hsc
    (Set.mem_insert _ _)).trans (mul_le_mul_right ?_ _)) _
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono (Set.indicator_le' (fun ε hε0 => ?_) fun _ _ => zero_le)
  by_cases hε1 : ε < r
  · rw [Set.indicator_of_mem (show ε ∈ Set.Ioo (0 : ℝ) r from ⟨hε0, hε1⟩)]
    have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, hε1.trans_le hr1⟩
    obtain ⟨m, hm0, hlog, hN⟩ := externalCoveringNumber_sampleVec_le z hb hε (hd ε hε)
    exact Metric.log_rpow_le_ofReal_sqrt hN hm0 hlog
  refine (Metric.log_rpow_le_ofReal_sqrt (L := 0) (externalCoveringNumber_sampleVec_le_one z hr hfr
    (not_lt.1 hε1)) one_pos (by simp)).trans ?_
  simp

/-- The mean square of a function bounded by `1` over a sample is at most `1`. -/
private lemma sum_sq_div_le_one {g : X → ℝ} (hg : ∀ x, |g x| ≤ 1) (z : ι → X) :
    (∑ i, g (z i) ^ 2) / Fintype.card ι ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact (sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).2 (hg (z i))).trans_eq (by simp)

/-- **The uniform law with the radius of the class under the empirical measure** (the first step of
van Handel, Problem 7.11(b)): the entropy integral stops at the largest norm in `L²(μₙ)` of the
functions of the class, where `μₙ` is the empirical measure. -/
theorem lintegral_iSup_abs_sum_sub_integral_le_of_shatters_radius [Countable T] [Nonempty T]
    {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) :
    ∫⁻ z, ENNReal.ofReal (⨆ t, |∑ i : ι, (f t (z i) - ∫ x, f t x ∂μ)|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      ENNReal.ofReal (18 * √(Fintype.card ι)) * ∫⁻ z,
        (∫⁻ ε in Set.Ioo (0 : ℝ) √(⨆ t, (∑ i, f t (z i) ^ 2) / Fintype.card ι),
          ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε))) ∂Measure.pi (fun _ : ι => μ) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hle (z : ι → X) (t : T) := sum_sq_div_le_one (hb t) z
  have hr0 (z : ι → X) : 0 ≤ ⨆ t, (∑ i, f t (z i) ^ 2) / Fintype.card ι :=
    Real.iSup_nonneg fun t => by positivity
  refine (lintegral_iSup_abs_sum_sub_integral_le_two_mul μ hm hb).trans ?_
  refine (mul_le_mul_right (lintegral_mono fun z => sum_iSup_abs_sum_labelSign_le z hb
    (sqrt_nonneg _) (sqrt_le_one.2 (ciSup_le (hle z))) (fun t => ?_) hd) _).trans_eq ?_
  · rw [sq_sqrt (hr0 z)]
    exact le_ciSup (f := fun t => (∑ i, f t (z i) ^ 2) / Fintype.card ι)
      ⟨1, Set.forall_mem_range.2 (hle z)⟩ t
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by finiteness),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- **The uniform law from the combinatorial dimension**: for a countable class of functions
bounded by `1` which shatters at scale `ε / 34` only sets of at most `d ε` points, the expected
largest deviation of a sum over `n` independent points from its mean is at most `18 √n` times
`∫₀¹ √(log 3 + 60 d(ε) log (4 / ε)) dε`. -/
theorem lintegral_iSup_abs_sum_sub_integral_le_of_shatters [Countable T] [Nonempty T]
    {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) :
    ∫⁻ z, ENNReal.ofReal (⨆ t, |∑ i : ι, (f t (z i) - ∫ x, f t x ∂μ)|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      ENNReal.ofReal (18 * √(Fintype.card ι)) * ∫⁻ ε in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε)) := by
  refine (lintegral_iSup_abs_sum_sub_integral_le_of_shatters_radius μ hm hb hd).trans
    (mul_le_mul_right ?_ _)
  refine (lintegral_mono fun z => lintegral_mono_set (Set.Ioo_subset_Ioo_right
    (sqrt_le_one.2 (ciSup_le fun t => sum_sq_div_le_one (hb t) z)))).trans_eq ?_
  simp

private lemma log_three_add_le (d : ℕ) : log 3 + 60 * d * (log 4 + 1) ≤ 144 * (d + 1) := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  have h2 := mul_le_mul_of_nonneg_left (show log 4 + 1 ≤ 12 / 5 by
    linarith only [h4, log_two_lt_d9]) (show (0 : ℝ) ≤ 60 * d by positivity)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith only [h2, h3, hd0]

/-- The entropy integral of a class of constant dimension `d` is at most `12 √(d + 1)`. -/
private lemma lintegral_sqrt_log_le (d : ℕ) :
    ∫⁻ ε in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal √(log 3 + 60 * d * log (4 / ε)) ≤
      ENNReal.ofReal (12 * √(d + 1)) := by
  refine (lintegral_mono_set Set.Ioo_subset_Ioc_self).trans ((lintegral_sqrt_add_mul_log_div_le
    (log_nonneg (by norm_num)) (by positivity) one_pos (by norm_num)).trans ?_)
  rw [one_mul, div_one]
  refine ENNReal.ofReal_le_ofReal (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith only [log_three_add_le d]

section VCClass

variable {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ] {C : Set (Set X)}

omit [IsProbabilityMeasure μ] in
/-- The expected largest deviation of the frequencies, from a bound for the deviation of the
sums. -/
private lemma integral_iSup_abs_average_le_of_lintegral_le [Nonempty ι] (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ z, ENNReal.ofReal (⨆ A : C, |∑ i : ι, (A.val.indicator (1 : X → ℝ) (z i) -
      ∫ x, A.val.indicator 1 x ∂μ)|) ∂Measure.pi (fun _ : ι => μ) ≤
        ENNReal.ofReal (B * Fintype.card ι)) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
      ∂Measure.pi (fun _ : ι => μ) ≤ B := by
  have : Countable C := hC.to_subtype
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have heq (z : ι → X) :
      (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|) =
        (⨆ A : C, |∑ i, (A.val.indicator (1 : X → ℝ) (z i) - ∫ x, A.val.indicator 1 x ∂μ)|) /
          Fintype.card ι := by
    rw [div_eq_inv_mul, Real.mul_iSup_of_nonneg (inv_nonneg.2 hn0.le)]
    refine iSup_congr fun A => ?_
    rw [← abs_of_nonneg (inv_nonneg.2 hn0.le), ← abs_mul]
    exact congrArg _ (by
      simp only [sum_sub_distrib, sum_const, card_univ, integral_indicator_one (hm _ A.property),
        nsmul_eq_mul]
      field_simp)
  simp only [heq]
  rw [integral_div, div_le_iff₀ hn0, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => Real.iSup_nonneg fun A => abs_nonneg _)
    (Measurable.aestronglyMeasurable (Measurable.iSup fun A => by
      have : Measurable (A.val.indicator (1 : X → ℝ)) :=
        measurable_one.indicator (hm _ A.property)
      fun_prop))]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The entropy bound for a class of indicators of VC dimension at most `d`, up to the radius under
the empirical measure, which is the square root of the largest frequency. -/
private lemma lintegral_iSup_abs_sum_indicator_le (hC : C.Countable) (hne : C.Nonempty)
    (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hvc : C.vcDimSet ≤ d) :
    ∫⁻ z, ENNReal.ofReal (⨆ A : C, |∑ i : ι, (A.val.indicator (1 : X → ℝ) (z i) -
        ∫ x, A.val.indicator 1 x ∂μ)|) ∂Measure.pi (fun _ : ι => μ) ≤
      ENNReal.ofReal (18 * √(Fintype.card ι)) * ∫⁻ z, (∫⁻ ε in
        Set.Ioo (0 : ℝ) √(⨆ A : C, (∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι),
          ENNReal.ofReal √(log 3 + 60 * d * log (4 / ε))) ∂Measure.pi (fun _ : ι => μ) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have h := lintegral_iSup_abs_sum_sub_integral_le_of_shatters_radius (ι := ι) (d := fun _ => d) μ
    (f := fun A : C => A.val.indicator 1) (fun A => measurable_one.indicator (hm _ A.property))
    (fun A x => by by_cases hx : x ∈ A.val <;> simp [hx]) fun ε hε I hI => by
      have hsub : (Set.range fun A : C => A.val.indicator (1 : X → ℝ)) ⊆
          (fun s => s.indicator (1 : X → ℝ)) '' C :=
        Set.range_subset_iff.2 fun A => ⟨A.val, A.property, rfl⟩
      exact_mod_cast (Set.vcDimSet_le_iff.1 hvc) I
        ((hI.mono hsub).exists_mem_iff_of_indicator (div_pos hε.1 (by norm_num)))
  have hsq (A : C) (x : X) : A.val.indicator (1 : X → ℝ) x ^ 2 = A.val.indicator 1 x := by
    by_cases hx : x ∈ A.val <;> simp [hx]
  simpa only [hsq] using h

/-- The frequency of a set in a sample is at most `1`. -/
private lemma sum_indicator_div_le_one (A : Set X) (z : ι → X) :
    (∑ i, A.indicator (1 : X → ℝ) (z i)) / Fintype.card ι ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact (sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) (z i)).trans_eq
    (by simp)

omit [IsProbabilityMeasure μ] in
/-- The largest deviation of the empirical frequencies of the sets of a countable class from their
probabilities is measurable. -/
theorem measurable_iSup_abs_average_indicator_sub (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) : Measurable fun z : ι → X =>
      ⨆ A : C, |(∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι - μ.real A.val| := by
  have : Countable C := hC.to_subtype
  refine Measurable.iSup fun A => ?_
  have : Measurable (A.val.indicator (1 : X → ℝ)) := measurable_one.indicator (hm _ A.property)
  fun_prop

/-- The empirical frequency of a set deviates from its probability by at most `1`. -/
theorem abs_average_indicator_sub_le_one (A : Set X) (z : ι → X) :
    |(∑ i, A.indicator (1 : X → ℝ) (z i)) / Fintype.card ι - μ.real A| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (div_nonneg (sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Nat.cast_nonneg _))
      (sum_indicator_div_le_one A z) measureReal_nonneg measureReal_le_one

/-- The largest deviation of the empirical frequencies of the sets of a countable class from their
probabilities is integrable for every finite measure on the samples. -/
theorem integrable_iSup_abs_average_indicator_sub (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (ν : Measure (ι → X)) [IsFiniteMeasure ν] :
    Integrable (fun z : ι → X =>
      ⨆ A : C, |(∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι - μ.real A.val|) ν :=
  .of_bound (measurable_iSup_abs_average_indicator_sub μ hC hm).aestronglyMeasurable 1
    (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun A => abs_nonneg _)]
      exact Real.iSup_le (fun A => abs_average_indicator_sub_le_one μ A.val z) zero_le_one)

/-- **The uniform law of large numbers for VC classes** ([van Handel], Corollary 7.18): for a
countable class of measurable sets of VC dimension at most `d` and `n` independent points, the
expected largest deviation of the empirical frequencies from the probabilities is at most
`216 √((d + 1) / n)`. -/
theorem integral_iSup_abs_average_indicator_sub_le [Nonempty ι] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hvc : C.vcDimSet ≤ d) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) ≤ 216 * √((d + 1) / Fintype.card ι) := by
  have : Nonempty C := hne.to_subtype
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine integral_iSup_abs_average_le_of_lintegral_le μ hC hm (by positivity)
    ((lintegral_iSup_abs_sum_indicator_le μ hC hne hm hvc).trans ?_)
  have hbound (z : ι → X) := (lintegral_mono_set (μ := volume)
    (f := fun ε => ENNReal.ofReal √(log 3 + 60 * d * log (4 / ε))) (Set.Ioo_subset_Ioo_right
      (sqrt_le_one.2 (ciSup_le fun A : C => sum_indicator_div_le_one A.val z)))).trans
        (lintegral_sqrt_log_le d)
  refine (mul_le_mul_right (lintegral_mono hbound) _).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), sqrt_div (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  have hs : (√(Fintype.card ι))⁻¹ * Fintype.card ι = √(Fintype.card ι) := by
    rw [inv_mul_eq_div, div_sqrt]
  linear_combination (-216 * √(d + 1)) * hs

/-- The largest frequency of the sets of a class with probabilities at most `δ` is in expectation at
most `δ` plus the expected largest deviation. -/
private lemma integral_iSup_average_indicator_le (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {δ : ℝ} (hδ : ∀ A ∈ C, μ.real A ≤ δ) :
    ∫ z, (⨆ A : C, (∑ i : ι, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι)
        ∂Measure.pi (fun _ : ι => μ) ≤
      δ + ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have hfm (A : C) : Measurable (A.val.indicator (1 : X → ℝ)) :=
    measurable_one.indicator (hm _ A.property)
  let q (A : C) (z : ι → X) : ℝ := (∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι
  have hq0 (A z) : 0 ≤ q A z := div_nonneg (sum_nonneg fun i _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Nat.cast_nonneg _)
  have hq1 (A z) : q A z ≤ 1 := sum_indicator_div_le_one A.val z
  have hqm (A) : Measurable (q A) := by have := hfm A; fun_prop
  have hdev (A z) : |q A z - μ.real A.val| ≤ 1 := abs_average_indicator_sub_le_one μ A.val z
  have hq : Integrable (fun z => ⨆ A, q A z) (Measure.pi fun _ : ι => μ) :=
    .of_bound (Measurable.iSup hqm).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun A => hq0 A z)]
      exact ciSup_le fun A => hq1 A z)
  have hD : Integrable (fun z => ⨆ A : C, |q A z - μ.real A.val|) (Measure.pi fun _ : ι => μ) :=
    integrable_iSup_abs_average_indicator_sub μ hC hm _
  calc ∫ z, (⨆ A : C, q A z) ∂Measure.pi (fun _ : ι => μ)
      ≤ ∫ z, (δ + ⨆ A : C, |q A z - μ.real A.val|) ∂Measure.pi (fun _ : ι => μ) := by
        refine integral_mono hq ((integrable_const _).add hD) fun z =>
          ciSup_le fun A => ?_
        have h1 := le_ciSup (f := fun A : C => |q A z - μ.real A.val|)
          ⟨1, Set.forall_mem_range.2 fun A => hdev A z⟩ A
        have h2 := le_abs_self (q A z - μ.real A.val)
        have h3 := hδ _ A.property
        linarith
    _ = δ + ∫ z, (⨆ A : C, |q A z - μ.real A.val|) ∂Measure.pi (fun _ : ι => μ) := by
        rw [integral_add (integrable_const _) hD, integral_const, probReal_univ, one_smul]

/-- The entropy integral up to the radius `√u` is at most `15 √(d + 1) u ^ (1 / 4)`. -/
private lemma lintegral_sqrt_log_le_radius (d : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫⁻ ε in Set.Ioo (0 : ℝ) √u, ENNReal.ofReal √(log 3 + 60 * d * log (4 / ε)) ≤
      ENNReal.ofReal (15 * √(d + 1) * √√u) := by
  rcases hu.eq_or_lt with rfl | hu0
  · simp
  obtain ⟨r, hr⟩ : ∃ r, r = √u := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ sqrt_pos.2 hu0
  have hr1 : r ≤ 1 := hr ▸ sqrt_le_one.2 hu1
  rw [← hr]
  refine (lintegral_mono_set Set.Ioo_subset_Ioc_self).trans ((lintegral_sqrt_add_mul_log_div_le
    (log_nonneg (by norm_num)) (by positivity) hr0 (by linarith)).trans ?_)
  refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have hlog : r * log (4 / r) ≤ r * log 4 + 1 := by
    have h := log_le_sub_one_of_pos (inv_pos.2 hr0)
    rw [log_inv] at h
    rw [log_div (by norm_num) hr0.ne']
    have := mul_le_mul_of_nonneg_left h hr0.le
    rw [mul_sub, mul_inv_cancel₀ hr0.ne'] at this
    linarith
  have h4 : 0 ≤ log (4 / r) := log_nonneg ((one_le_div hr0).2 (by linarith))
  have h3 := log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  rw [mul_pow, mul_pow, mul_pow]
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt hr0.le]
  have hd := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 60 * d by positivity)
  have hd1 := mul_le_mul_of_nonneg_left (log_three_add_le d) hr0.le
  have hd2 : r * (log 3 + 60 * d * (log (4 / r) + 1)) ≤ 225 * (d + 1) := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : r * (144 * (d + 1)) ≤ 144 * (d + 1) := mul_le_of_le_one_left (by positivity) hr1
    linarith
  linear_combination r * hd2

/-- **The small sets of a VC class** (van Handel, the step from Problem 7.11(b) to (c)). For a
countable class of measurable sets of VC dimension at most `d` and probability at most `δ`, the
expected largest deviation of the frequencies in a sample of size `n` from the probabilities is at
most `270 √((d + 1) / n) (δ + 216 √((d + 1) / n)) ^ (1 / 4)`. So the largest deviation, multiplied
by `√n`, is small for `δ` small, uniformly for large `n`. -/
theorem integral_iSup_abs_average_indicator_sub_le_of_measureReal_le [Nonempty ι]
    (hC : C.Countable) (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ}
    (hvc : C.vcDimSet ≤ d) {δ : ℝ} (hδ : ∀ A ∈ C, μ.real A ≤ δ) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      270 * √((d + 1) / Fintype.card ι) * √√(δ + 216 * √((d + 1) / Fintype.card ι)) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hfm (A : C) : Measurable (A.val.indicator (1 : X → ℝ)) :=
    measurable_one.indicator (hm _ A.property)
  -- the largest frequency
  let M (z : ι → X) : ℝ := ⨆ A : C, (∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι
  have hMm : Measurable M := Measurable.iSup fun A => by have := hfm A; fun_prop
  have hM0 (z) : 0 ≤ M z := Real.iSup_nonneg fun A => div_nonneg (sum_nonneg fun i _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Nat.cast_nonneg _)
  have hM1 (z) : M z ≤ 1 := ciSup_le fun A => sum_indicator_div_le_one A.val z
  have hint {g : (ι → X) → ℝ} (hg : Measurable g) (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) :
      Integrable g (Measure.pi fun _ : ι => μ) :=
    .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [norm_eq_abs, abs_of_nonneg (h0 z)]
      exact h1 z)
  -- Jensen's inequality, twice
  have hJ {g : (ι → X) → ℝ} (hg : Measurable g) (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) :
      ∫ z, √(g z) ∂Measure.pi (fun _ : ι => μ) ≤ √(∫ z, g z ∂Measure.pi fun _ : ι => μ) :=
    strictConcaveOn_sqrt.concaveOn.le_map_integral continuous_sqrt.continuousOn isClosed_Ici
      (ae_of_all _ h0) (hint hg h0 h1) (hint hg.sqrt (fun _ => sqrt_nonneg _)
        fun z => sqrt_le_one.2 (h1 z))
  have hMean : ∫ z, M z ∂Measure.pi (fun _ : ι => μ) ≤
      δ + 216 * √((d + 1) / Fintype.card ι) :=
    (integral_iSup_average_indicator_le μ hC hne hm hδ).trans
      (add_le_add_right (integral_iSup_abs_average_indicator_sub_le μ hC hne hm hvc) δ)
  have hroot : ∫ z, √√(M z) ∂Measure.pi (fun _ : ι => μ) ≤
      √√(δ + 216 * √((d + 1) / Fintype.card ι)) :=
    (hJ hMm.sqrt (fun _ => sqrt_nonneg _) fun z => sqrt_le_one.2 (hM1 z)).trans
      (sqrt_le_sqrt ((hJ hMm hM0 hM1).trans (sqrt_le_sqrt hMean)))
  refine integral_iSup_abs_average_le_of_lintegral_le μ hC hm (by positivity)
    ((lintegral_iSup_abs_sum_indicator_le μ hC hne hm hvc).trans ?_)
  have hbound : ∫⁻ z, (∫⁻ ε in Set.Ioo (0 : ℝ) √(M z),
      ENNReal.ofReal √(log 3 + 60 * d * log (4 / ε))) ∂Measure.pi (fun _ : ι => μ) ≤
        ENNReal.ofReal (15 * √(d + 1) * √√(δ + 216 * √((d + 1) / Fintype.card ι))) := by
    refine (lintegral_mono fun z => lintegral_sqrt_log_le_radius d (hM0 z) (hM1 z)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint hMm.sqrt.sqrt (fun _ => sqrt_nonneg _)
      fun z => sqrt_le_one.2 (sqrt_le_one.2 (hM1 z))).const_mul _)
        (ae_of_all _ fun z => by positivity), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  refine (mul_le_mul_right hbound _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), sqrt_div (by positivity)]
  congr 1
  have hs : (√(Fintype.card ι))⁻¹ * Fintype.card ι = √(Fintype.card ι) := by
    rw [inv_mul_eq_div, div_sqrt]
  linear_combination
    (-270 * √(d + 1) * √√(δ + 216 * (√(d + 1) / √(Fintype.card ι)))) * hs

/-- The mean of the root of the largest frequency, by Jensen's inequality. -/
private lemma integral_sqrt_iSup_average_indicator_le (hC : C.Countable) (hne : C.Nonempty)
    (hm : ∀ A ∈ C, MeasurableSet A) {δ : ℝ} (hδ : ∀ A ∈ C, μ.real A ≤ δ) :
    Integrable (fun z : ι → X =>
        √(⨆ A : C, (∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι))
          (Measure.pi fun _ : ι => μ) ∧
      ∫ z, √(⨆ A : C, (∑ i : ι, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι)
          ∂Measure.pi (fun _ : ι => μ) ≤
        √(δ + ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
          ∂Measure.pi (fun _ : ι => μ)) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have hfm (A : C) : Measurable (A.val.indicator (1 : X → ℝ)) :=
    measurable_one.indicator (hm _ A.property)
  let M (z : ι → X) : ℝ := ⨆ A : C, (∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι
  have hMm : Measurable M := Measurable.iSup fun A => by have := hfm A; fun_prop
  have hM0 (z) : 0 ≤ M z := Real.iSup_nonneg fun A => div_nonneg (sum_nonneg fun i _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Nat.cast_nonneg _)
  have hM1 (z) : M z ≤ 1 := ciSup_le fun A => sum_indicator_div_le_one A.val z
  have hint {g : (ι → X) → ℝ} (hg : Measurable g) (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) :
      Integrable g (Measure.pi fun _ : ι => μ) :=
    .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [norm_eq_abs, abs_of_nonneg (h0 z)]
      exact h1 z)
  have hMi := hint hMm.sqrt (fun _ => sqrt_nonneg _) fun z => sqrt_le_one.2 (hM1 z)
  exact ⟨hMi, (strictConcaveOn_sqrt.concaveOn.le_map_integral continuous_sqrt.continuousOn
    isClosed_Ici (ae_of_all _ hM0) (hint hMm hM0 hM1) hMi).trans
      (sqrt_le_sqrt (integral_iSup_average_indicator_le μ hC hne hm hδ))⟩

/-- The entropy integral up to `u ≤ 1` is at most `(u + v) √(60 (d + 1) (5 / 2 + log⁺ v⁻¹))`, for
every `v > 0`. -/
private lemma lintegral_sqrt_log_le_add (d : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 < v) :
    ∫⁻ ε in Set.Ioo (0 : ℝ) u, ENNReal.ofReal √(log 3 + 60 * d * log (4 / ε)) ≤
      ENNReal.ofReal ((u + v) * √(60 * (d + 1) * (5 / 2 + log⁺ v⁻¹))) := by
  obtain ⟨w, hw⟩ : ∃ w, w = max u (min v 1) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ lt_max_of_lt_right (lt_min hv one_pos)
  have hw1 : w ≤ 1 := hw ▸ max_le hu1 (min_le_right _ _)
  have hwuv : w ≤ u + v := hw ▸ max_le (by linarith) ((min_le_left _ _).trans (by linarith))
  have hlog : log (4 / w) + 1 ≤ 5 / 2 + log⁺ v⁻¹ := by
    have h1 : -log w ≤ log⁺ v⁻¹ := by
      rcases le_total v 1 with h | h
      · have h2 : v ≤ w := by simp [hw, h]
        rw [← log_inv]
        exact (log_le_log (inv_pos.2 hw0) (inv_anti₀ hv h2)).trans (le_max_right _ _)
      · have h2 : w = 1 := hw1.antisymm (by simp [hw, h])
        simpa [h2] using posLog_nonneg
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
    rw [log_div four_ne_zero hw0.ne']
    linarith [log_two_lt_d9]
  have h3 : log 3 ≤ 2 := (log_le_sub_one_of_pos three_pos).trans_eq (by norm_num)
  have hp : 0 ≤ log⁺ v⁻¹ := posLog_nonneg
  refine (lintegral_mono_set ((Set.Ioo_subset_Ioo_right (hw ▸ le_max_left _ _)).trans
    Set.Ioo_subset_Ioc_self)).trans ((lintegral_sqrt_add_mul_log_div_le
      (log_nonneg (by norm_num)) (by positivity) hw0 (by linarith)).trans ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul hwuv (sqrt_le_sqrt ?_) (sqrt_nonneg _)
    (by positivity))
  have h5 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 60 * d by positivity)
  linarith

/-- **The small sets of a VC class, with the variance factor** (Boucheron, Lugosi and Massart,
Theorem 13.7, with other constants). For a countable class of measurable sets of VC dimension at
most `d` and probability at most `σ²`, let `q = √(60 (d + 1) (5 / 2 + log⁺ σ⁻¹))`. If
`18 q ≤ √n σ`, then the expected largest deviation of the frequencies in a sample of size `n` from
the probabilities is at most `72 σ q / √n`. -/
theorem integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq [Nonempty ι]
    (hC : C.Countable) (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ}
    (hvc : C.vcDimSet ≤ d) {σ : ℝ} (hσ : 0 < σ) (h : ∀ A ∈ C, μ.real A ≤ σ ^ 2)
    (hσn : 18 * √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) ≤ √(Fintype.card ι) * σ) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      72 * σ * √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) / √(Fintype.card ι) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have hs0 : 0 < √(Fintype.card ι : ℝ) := sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  set q := √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) with hq
  have hq0 : 0 ≤ q := sqrt_nonneg _
  set e := ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
    ∂Measure.pi (fun _ : ι => μ) with he
  have he0 : 0 ≤ e := integral_nonneg fun z => Real.iSup_nonneg fun A => abs_nonneg _
  obtain ⟨hMi, hroot⟩ := integral_sqrt_iSup_average_indicator_le (ι := ι) μ hC hne hm h
  replace hroot := hroot.trans (sqrt_le_iff.2 ⟨by positivity, show _ ≤ (σ + e / (2 * σ)) ^ 2 by
    have h1 : (σ + e / (2 * σ)) ^ 2 = σ ^ 2 + e + (e / (2 * σ)) ^ 2 := by
      field_simp
      ring
    rw [h1]
    exact le_add_of_nonneg_right (sq_nonneg _)⟩)
  have hi : Integrable (fun z : ι → X => (√(⨆ A : C, (∑ i, A.val.indicator (1 : X → ℝ) (z i)) /
      Fintype.card ι) + σ) * q) (Measure.pi fun _ : ι => μ) :=
    (hMi.add (integrable_const σ)).mul_const q
  have key : e ≤ 18 * q / √(Fintype.card ι) * (2 * σ + e / (2 * σ)) := by
    refine integral_iSup_abs_average_le_of_lintegral_le μ hC hm (by positivity)
      ((lintegral_iSup_abs_sum_indicator_le μ hC hne hm hvc).trans ?_)
    refine (mul_le_mul_right (lintegral_mono fun z => lintegral_sqrt_log_le_add d
      (sqrt_nonneg _) (sqrt_le_one.2 (ciSup_le fun A : C => sum_indicator_div_le_one A.val z)) hσ)
        _).trans ?_
    rw [← hq, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by positivity),
      ← ENNReal.ofReal_mul (by positivity), integral_mul_const]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add hMi (integrable_const σ), integral_const, probReal_univ, one_smul]
    have h2 : 18 * q / √(Fintype.card ι) * (2 * σ + e / (2 * σ)) * Fintype.card ι =
        18 * √(Fintype.card ι) * ((2 * σ + e / (2 * σ)) * q) := by
      nth_rw 2 [← mul_self_sqrt (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hq0)
      (by positivity)
  have h3 : 18 * q / √(Fintype.card ι) * (e / (2 * σ)) ≤ e / 2 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_right hσn he0]
  have h4 : 72 * σ * q / √(Fintype.card ι) = 2 * (18 * q / √(Fintype.card ι) * (2 * σ)) := by ring
  rw [h4]
  linarith

end VCClass

/-- **A single set has VC dimension `0` and a positive expected deviation**: with one point drawn
uniformly from two, the frequency of one of them differs from its probability by `1 / 2`. So the
rate `√(vc / n)` of [van Handel], Corollary 7.18, needs `vc + 1` in place of `vc`. -/
theorem vcDimSet_singleton_and_integral_abs_sub :
    ({{true}} : Set (Set Bool)).vcDimSet = 0 ∧
      ∫ z : Fin 1 → Bool, |({true} : Set Bool).indicator (1 : Bool → ℝ) (z 0) -
          (uniformOn (Set.univ : Set Bool)).real {true}|
        ∂Measure.pi (fun _ => uniformOn (Set.univ : Set Bool)) = 1 / 2 := by
  refine ⟨nonpos_iff_eq_zero.1 (Set.vcDimSet_le_iff.2 fun s hs => ?_), ?_⟩
  · have hs0 : s = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨A, hA, h1⟩ := hs ∅ (empty_subset s)
      obtain ⟨B, hB, h2⟩ := hs s Subset.rfl
      rw [Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact notMem_empty x ((h1 x hx).1 ((h2 x hx).2 hx))
    simp [hs0]
  have hhalf : (uniformOn (Set.univ : Set Bool)).real {true} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
    simp
  have h (b : Bool) : |({true} : Set Bool).indicator (1 : Bool → ℝ) b - 1 / 2| = 1 / 2 := by
    cases b <;> norm_num
  simp only [hhalf, h, integral_const, probReal_univ, one_smul]

/-- A countable subclass has the same largest signed sums on a sample. -/
private lemma exists_countable_iSup_labelSign_eq [Nonempty T] (hb : ∀ t x, |f t x| ≤ 1)
    (z : ι → X) :
    ∃ s : Set T, s.Countable ∧ s.Nonempty ∧ ∀ σ : ι → Bool,
      ⨆ t : s, ∑ i, labelSign (σ i) * f t (z i) = ⨆ t, ∑ i, labelSign (σ i) * f t (z i) := by
  refine exists_countable_forall_ciSup_eq (fun (σ : ι → Bool) t => ∑ i, labelSign (σ i) * f t (z i))
    fun σ => ⟨Fintype.card ι, Set.forall_mem_range.2 fun t => ?_⟩
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum fun i _ => show |labelSign (σ i) * f t (z i)| ≤ 1 by
    simpa [abs_mul] using hb t (z i)).trans_eq (by simp)

/-- **Rademacher complexity from the combinatorial dimension**: for any class of functions bounded
by `1` and any `n` points, the empirical Rademacher complexity is at most `9 / √n` times
`∫₀¹ √(log 3 + 60 d(ε) log (4 / ε)) dε`. No measurability or countability is needed. -/
theorem empiricalRademacherComplexity_le_of_shatters [Nonempty T] (hb : ∀ t x, |f t x| ≤ 1)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    ENNReal.ofReal (empiricalRademacherComplexity f z).toReal ≤
      ENNReal.ofReal (9 / √n) * ∫⁻ ε in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, hsc, hsne, hsup⟩ := exists_countable_iSup_labelSign_eq hb z
  have : Countable s := hsc.to_subtype
  have : Nonempty s := hsne.to_subtype
  have h := sum_iSup_abs_sum_labelSign_le (f := fun t : s => f t.val) (d := d) z
    (fun t x => hb t.val x) zero_le_one le_rfl
    (fun t => (sum_sq_div_le_one (hb t.val) z).trans_eq (one_pow 2).symm) fun ε hε I hI =>
      hd ε hε I (hI.mono (Set.range_subset_iff.2 fun t => Set.mem_range_self t.val))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set I := ∫⁻ ε in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε))
  have hR : (empiricalRademacherComplexity f z).toReal ≤ (n : ℝ)⁻¹ *
      (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, ⨆ t : s, |∑ i, labelSign (σ i) * f t (z i)|) := by
    rw [ProbabilityTheory.toReal_empiricalRademacherComplexity (C := 1) hb,
      mul_left_comm (n : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [← Real.mul_iSup_of_nonneg (inv_nonneg.2 hn0.le), ← hsup]
    refine mul_le_mul_of_nonneg_left (ciSup_mono ?_ fun t => le_abs_self _)
      (inv_nonneg.2 hn0.le)
    refine ⟨n, Set.forall_mem_range.2 fun t => (abs_sum_le_sum_abs _ _).trans ?_⟩
    refine (sum_le_sum fun i _ => show |labelSign (σ i) * f t (z i)| ≤ 1 by
      simpa [abs_mul] using hb t (z i)).trans_eq (by simp)
  refine (ENNReal.ofReal_le_ofReal hR).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun σ _ => Real.iSup_nonneg fun t => abs_nonneg _]
  rw [ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ n by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [Fintype.card_fin] at h
  refine (mul_le_mul_right h _).trans_eq ?_
  have hs : (n : ℝ)⁻¹ * √n = (√n)⁻¹ := by
    rw [inv_mul_eq_div, sqrt_div_self']
    exact one_div _
  have hc : ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal √n * 9 = ENNReal.ofReal (9 / √n) := by
    rw [← ENNReal.ofReal_mul (by positivity), hs, div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity)]
    simp
  rw [← hc]
  ring

/-- **The Rademacher complexity of a VC class** is at most `108 √((d + 1) / n)`. -/
theorem empiricalRademacherComplexity_indicator_le {C : Set (Set X)} (hne : C.Nonempty) {d : ℕ}
    (hvc : C.vcDimSet ≤ d) {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    (empiricalRademacherComplexity (fun A : C => A.val.indicator 1) z).toReal ≤
      108 * √((d + 1) / n) := by
  have : Nonempty C := hne.to_subtype
  set f : C → X → ℝ := fun A => A.val.indicator 1 with hf
  have hf1 (A : C) (x : X) : |f A x| ≤ 1 := by
    by_cases hx : x ∈ A.val <;> simp [hf, hx]
  have h := empiricalRademacherComplexity_le_of_shatters (d := fun _ => d) hf1
    (fun ε hε I hI => by
      have hsub : Set.range f ⊆ (fun s => s.indicator (1 : X → ℝ)) '' C :=
        Set.range_subset_iff.2 fun A => ⟨A.val, A.property, rfl⟩
      exact_mod_cast (Set.vcDimSet_le_iff.1 hvc) I
        ((hI.mono hsub).exists_mem_iff_of_indicator (div_pos hε.1 (by norm_num)))) hn z
  have hbound := h.trans (mul_le_mul_right (lintegral_sqrt_log_le d) _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hbound
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hbound.trans_eq (congrArg _ ?_))
  rw [sqrt_div (by positivity)]
  ring

end ProbabilityTheory
