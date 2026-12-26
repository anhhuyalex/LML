/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
public import LeanMachineLearning.ForMathlib.Topology.Order.CountableSubfamilySup
public import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
public import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGeneralization
public import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform laws of large numbers from the combinatorial dimension

For `n` independent points of law `μ` and a countable class of functions bounded by `1`, the
expected largest deviation of a sample sum from its mean is at most `200 √n` times an entropy
integral in which the covering numbers are replaced by the combinatorial dimension. For a class of
sets of VC dimension `d` this is the optimal rate `√((d + 1) / n)`.

The proof symmetrizes, applies Dudley's entropy integral to the Rademacher sums on the sample, and
bounds the covering numbers under the empirical measure.

## Main results

* `ProbabilityTheory.lintegral_iSup_abs_sum_sub_integral_le_of_shatters`: the bound for a class of
  functions.
* `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le`: the uniform law for a class of
  sets of finite VC dimension.
* `ProbabilityTheory.empiricalRademacherComplexity_le_of_shatters` and
  `ProbabilityTheory.empiricalRademacherComplexity_indicator_le`: the same bounds for the
  empirical Rademacher complexity on any sample.
* `ProbabilityTheory.vcDimSet_singleton_and_integral_abs_sub`: a single set has VC dimension `0`
  and a positive expected deviation, so the rate cannot be `√(d / n)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 7.18.
-/

public section

open Finset MeasureTheory Real TauCeti TauCeti.Probability FunctionClass
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {X T ι : Type*} [Fintype ι] {f : T → X → ℝ} {d : ℝ → ℕ}

/-- The square root of the logarithm of a covering number of size at most `m`. -/
private lemma toENNReal_log_rpow_le {N : ℕ∞} {m : ℕ} {L : ℝ} (hN : N ≤ m) (hm : 0 < m)
    (hL : log m ≤ L) :
    (ENNReal.log (N : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal (√L) := by
  have h0 : 0 ≤ log m := log_nonneg (by exact_mod_cast hm)
  have h1 : (ENNReal.log (N : ℝ≥0∞)).toENNReal ≤ ENNReal.ofReal L := by
    have h2 : (N : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hN
    refine (EReal.toENNReal_le_toENNReal (ENNReal.log_le_log h2)).trans ?_
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by exact_mod_cast hm),
      EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal hL
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (h0.trans hL) (by norm_num), sqrt_eq_rpow, one_div]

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
private lemma exists_finset_sampleVec_net [Nonempty ι] {F : Set (X → ℝ)} {mX : MeasurableSpace X}
    (z : ι → X) (hm : ∀ g ∈ F, Measurable g)
    (hb : ∀ g ∈ F, ∀ x, |g x| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) {k : ℕ}
    (hd : ∀ I : Finset X, Shatters F (ε / 34) I → #I ≤ k) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧ log #G ≤ 60 * k * log (4 / ε) ∧
      ∀ g ∈ F, ∃ h ∈ G, dist (sampleVec z g) (sampleVec z h) < ε := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set ν : Measure X := (empiricalFiniteMeasure z : Measure X)
  obtain ⟨G, hG, hcard, hcov⟩ := exists_finset_cover_of_shatters_card_le (μ := ν) le_rfl hε hε2
    (fun g hg => (hm g hg).aemeasurable) hb hd
  refine ⟨G, hG, hcard.trans_eq (by ring), fun g hg => ?_⟩
  obtain ⟨h, hhG, hlt⟩ := hcov g hg
  refine ⟨h, hhG, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [lintegral_empiricalFiniteMeasure (by
    have := hm g hg
    have := hm h (hG hhG)
    fun_prop)] at hlt
  simp only [rpow_two, sq_abs] at hlt
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hn, ← ENNReal.ofReal_mul (by positivity)] at hlt
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), inv_mul_eq_div] at hlt
  rwa [dist_sampleVec_sq]

/-- The vectors of the class and their negatives, together with `0`. -/
private lemma externalCoveringNumber_sampleVec_le [Nonempty ι] [Nonempty T]
    {mX : MeasurableSpace X} (z : ι → X) (hm : ∀ t, Measurable (f t))
    (hb : ∀ t x, |f t x| ≤ 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hd : ∀ I : Finset X, Shatters (Set.range f) (ε / 34) I → #I ≤ k) :
    ∃ m : ℕ, 0 < m ∧ log m ≤ log 3 + 60 * k * log (4 / ε) ∧
      Metric.externalCoveringNumber ε.toNNReal
        (insert 0 (Set.range (fun t => sampleVec z (f t)) ∪
          Set.range fun t => -sampleVec z (f t))) ≤ m := by
  obtain ⟨G, hG, hcard, hcov⟩ := exists_finset_sampleVec_net (F := Set.range f) z
    (Set.forall_mem_range.2 hm) (Set.forall_mem_range.2 hb) hε.1 (by linarith only [hε.2]) hd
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

/-- Past radius `1` one point covers the sample vectors. -/
private lemma externalCoveringNumber_sampleVec_le_one (z : ι → X) (hb : ∀ t x, |f t x| ≤ 1)
    {ε : ℝ} (hε : 1 ≤ ε) :
    Metric.externalCoveringNumber ε.toNNReal
      (insert 0 (Set.range (fun t => sampleVec z (f t)) ∪
        Set.range fun t => -sampleVec z (f t))) ≤ (1 : ℕ) := by
  have hnorm (t : T) : ‖sampleVec z (f t)‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    simp only [div_pow, sq_sqrt (Nat.cast_nonneg _), ← sum_div]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    refine (sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).2 (hb t (z i))).trans_eq ?_
    simp
  refine le_of_le_of_eq (Metric.IsCover.externalCoveringNumber_le_encard
    (C := {0}) fun v hv => ⟨0, rfl, ?_⟩) (by simp)
  change edist v 0 ≤ (ε.toNNReal : ℝ≥0∞)
  rw [edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hε)
  rcases hv with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp
  · exact hnorm t
  exact (norm_neg _).trans_le (hnorm t)

/-- The Rademacher sums on a fixed sample, bounded by the entropy integral of the dimension. -/
private lemma sum_iSup_abs_sum_labelSign_le [DecidableEq ι] [Nonempty ι] [Countable T]
    [Nonempty T] {mX : MeasurableSpace X} (z : ι → X)
    (hm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * f t (z i)|) ≤
      ENNReal.ofReal √(Fintype.card ι) * (100 * ∫⁻ ε in Set.Ioo (0 : ℝ) 1,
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
  by_cases hε1 : ε < 1
  · rw [Set.indicator_of_mem (show ε ∈ Set.Ioo (0 : ℝ) 1 from ⟨hε0, hε1⟩)]
    obtain ⟨m, hm0, hlog, hN⟩ := externalCoveringNumber_sampleVec_le z hm hb ⟨hε0, hε1⟩
      (hd ε ⟨hε0, hε1⟩)
    exact toENNReal_log_rpow_le hN hm0 hlog
  refine (toENNReal_log_rpow_le (L := 0) (externalCoveringNumber_sampleVec_le_one z hb
    (not_lt.1 hε1)) one_pos (by simp)).trans ?_
  simp

/-- **The uniform law from the combinatorial dimension**: for a countable class of functions
bounded by `1` which shatters at scale `ε / 34` only sets of at most `d ε` points, the expected
largest deviation of a sum over `n` independent points from its mean is at most `200 √n` times
`∫₀¹ √(log 3 + 60 d(ε) log (4 / ε)) dε`. -/
theorem lintegral_iSup_abs_sum_sub_integral_le_of_shatters [Countable T] [Nonempty T]
    {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) :
    ∫⁻ z, ENNReal.ofReal (⨆ t, |∑ i : ι, (f t (z i) - ∫ x, f t x ∂μ)|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      ENNReal.ofReal (200 * √(Fintype.card ι)) * ∫⁻ ε in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε)) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  refine (lintegral_iSup_abs_sum_sub_integral_le_two_mul μ hm hb).trans ?_
  refine (mul_le_mul_right (lintegral_mono fun z =>
    sum_iSup_abs_sum_labelSign_le z hm hb hd) _).trans_eq ?_
  simp only [lintegral_const, measure_univ, mul_one]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

private lemma integrableOn_log_unit : IntegrableOn log (Set.Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    intervalIntegral.intervalIntegrable_log'

private lemma integral_log_unit : ∫ ε in Set.Ioo (0 : ℝ) 1, log ε = -1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_log]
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
  set c : ℝ := 12 * √(d + 1) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = 144 * (d + 1) := by
    rw [hc, mul_pow, sq_sqrt (by positivity)]
    ring
  set a : ℝ → ℝ := fun ε => log 3 + 60 * d * (log 4 - log ε) with ha
  have hae : ∀ᵐ ε ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ENNReal.ofReal √(log 3 + 60 * d * log (4 / ε)) ≤ ENNReal.ofReal ((a ε / c + c) / 2) ∧
        0 ≤ (a ε / c + c) / 2 := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun ε hε => ?_)
    have hlog : log (4 / ε) = log 4 - log ε := log_div four_ne_zero hε.1.ne'
    have h0 : 0 ≤ a ε := by
      have h1 : 0 ≤ log (4 / ε) := log_nonneg ((one_le_div hε.1).2 (by linarith only [hε.2]))
      rw [hlog] at h1
      exact add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (by positivity) h1)
    refine ⟨ENNReal.ofReal_le_ofReal ?_, div_nonneg (add_nonneg (div_nonneg h0 hc0.le) hc0.le)
      zero_le_two⟩
    rw [hlog, div_add' _ _ _ hc0.ne', div_div, le_div_iff₀ (by positivity)]
    have h := sq_nonneg (√(a ε) - c)
    rw [sub_sq, sq_sqrt h0] at h
    change √(a ε) * (c * 2) ≤ a ε + c * c
    linarith only [h]
  have hconst (b : ℝ) : IntegrableOn (fun _ : ℝ => b) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have h2 : IntegrableOn (fun ε => 60 * d * (log 4 - log ε)) (Set.Ioo (0 : ℝ) 1) :=
    ((hconst (log 4)).sub integrableOn_log_unit).const_mul _
  have hai : IntegrableOn a (Set.Ioo (0 : ℝ) 1) := (hconst (log 3)).add h2
  have hint : ∫ ε in Set.Ioo (0 : ℝ) 1, a ε = log 3 + 60 * d * (log 4 + 1) := by
    simp only [ha]
    rw [integral_add (hconst (log 3)) h2, integral_const_mul,
      integral_sub (hconst (log 4)) integrableOn_log_unit, integral_log_unit]
    simp
  have hbi : IntegrableOn (fun ε => (a ε / c + c) / 2) (Set.Ioo (0 : ℝ) 1) :=
    ((hai.div_const c).add (hconst c)).div_const 2
  refine (lintegral_mono_ae (hae.mono fun _ h => h.1)).trans ?_
  have hval : ∫ ε in Set.Ioo (0 : ℝ) 1, (a ε / c + c) =
      (log 3 + 60 * d * (log 4 + 1)) / c + ∫ _ in Set.Ioo (0 : ℝ) 1, c := by
    rw [integral_add (hai.div_const c) (hconst c), integral_div, hint]
  rw [← ofReal_integral_eq_lintegral_ofReal hbi (hae.mono fun _ h => h.2), integral_div, hval]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : log 3 + 60 * d * (log 4 + 1) ≤ c ^ 2 := hc2 ▸ log_three_add_le d
  have h := div_le_div_of_nonneg_right hsum hc0.le
  rw [sq, mul_self_div_self] at h
  rw [show ∫ _ in Set.Ioo (0 : ℝ) 1, c = c by simp]
  linarith only [h]

/-- **The uniform law of large numbers for VC classes** ([van Handel], Corollary 7.18): for a
countable class of measurable sets of VC dimension at most `d` and `n` independent points, the
expected largest deviation of the empirical frequencies from the probabilities is at most
`2400 √((d + 1) / n)`. -/
theorem integral_iSup_abs_average_indicator_sub_le [Nonempty ι] {mX : MeasurableSpace X}
    (μ : Measure X) [IsProbabilityMeasure μ] {C : Set (Set X)} (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hvc : C.vcDimSet ≤ d) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) ≤ 2400 * √((d + 1) / Fintype.card ι) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  set f : C → X → ℝ := fun A => A.val.indicator 1 with hf
  have hfm (A : C) : Measurable (f A) := measurable_one.indicator (hm _ A.property)
  have hf1 (A : C) (x : X) : |f A x| ≤ 1 := by
    by_cases hx : x ∈ A.val <;> simp [hf, hx]
  have h := lintegral_iSup_abs_sum_sub_integral_le_of_shatters (ι := ι) (d := fun _ => d) μ hfm hf1
    fun ε hε I hI => by
      have hsub : Set.range f ⊆ (fun s => s.indicator (1 : X → ℝ)) '' C :=
        Set.range_subset_iff.2 fun A => ⟨A.val, A.property, rfl⟩
      exact_mod_cast (Set.vcDimSet_le_iff.1 hvc) I
        ((hI.mono hsub).exists_mem_iff_of_indicator (div_pos hε.1 (by norm_num)))
  have hmean (A : C) : ∫ x, f A x ∂μ = μ.real A.val := integral_indicator_one (hm _ A.property)
  have heq (z : ι → X) : (⨆ A : C, |(∑ i, f A (z i)) / n - μ.real A.val|) =
      (⨆ A : C, |∑ i, (f A (z i) - ∫ x, f A x ∂μ)|) / n := by
    rw [div_eq_inv_mul, Real.mul_iSup_of_nonneg (inv_nonneg.2 hn0.le)]
    refine iSup_congr fun A => ?_
    rw [← abs_of_nonneg (inv_nonneg.2 hn0.le), ← abs_mul]
    exact congrArg _ (by
      simp only [sum_sub_distrib, sum_const, card_univ, hmean, nsmul_eq_mul, ← hn]
      field_simp)
  change ∫ z, (⨆ A : C, |(∑ i, f A (z i)) / n - μ.real A.val|) ∂Measure.pi (fun _ : ι => μ) ≤ _
  simp only [heq]
  rw [integral_div, div_le_iff₀ hn0]
  have hbound := h.trans (mul_le_mul_right (lintegral_sqrt_log_le d) _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hbound
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => Real.iSup_nonneg fun A => abs_nonneg _)
    (Measurable.aestronglyMeasurable (Measurable.iSup fun A => by
      have := hfm A
      fun_prop))]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound.trans_eq (congrArg _ ?_))
  have hs : (√n)⁻¹ * n = √n := by rw [inv_mul_eq_div, div_sqrt]
  rw [sqrt_div (by positivity), ← hn]
  linear_combination (-2400 * √(d + 1)) * hs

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
by `1` and any `n` points, the empirical Rademacher complexity is at most `100 / √n` times
`∫₀¹ √(log 3 + 60 d(ε) log (4 / ε)) dε`. No measurability or countability is needed. -/
theorem empiricalRademacherComplexity_le_of_shatters [Nonempty T] (hb : ∀ t x, |f t x| ≤ 1)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    ENNReal.ofReal (empiricalRademacherComplexity f z).toReal ≤
      ENNReal.ofReal (100 / √n) * ∫⁻ ε in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, hsc, hsne, hsup⟩ := exists_countable_iSup_labelSign_eq hb z
  have : Countable s := hsc.to_subtype
  have : Nonempty s := hsne.to_subtype
  have h := sum_iSup_abs_sum_labelSign_le (mX := ⊤) (f := fun t : s => f t.val) (d := d) z
    (fun _ => measurable_from_top) (fun t x => hb t.val x) fun ε hε I hI =>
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
  have hc : ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal √n * 100 = ENNReal.ofReal (100 / √n) := by
    rw [← ENNReal.ofReal_mul (by positivity), hs, div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  rw [← hc]
  ring

/-- **The Rademacher complexity of a VC class** is at most `1200 √((d + 1) / n)`. -/
theorem empiricalRademacherComplexity_indicator_le {C : Set (Set X)} (hne : C.Nonempty) {d : ℕ}
    (hvc : C.vcDimSet ≤ d) {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    (empiricalRademacherComplexity (fun A : C => A.val.indicator 1) z).toReal ≤
      1200 * √((d + 1) / n) := by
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
