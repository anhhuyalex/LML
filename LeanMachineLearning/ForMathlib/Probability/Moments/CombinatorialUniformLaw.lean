/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimCovering
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimImage
import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGeneralization
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralCoveringExponent
import LeanMachineLearning.ForMathlib.Topology.Order.CountableSubfamilySup
import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import TauCeti.Statistics.Learning.Rademacher.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AntitonePrimitiveTangent
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Moments.LocalizedEntropyIntegral
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherSampleEntropy
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization

/-!
# Uniform laws of large numbers from the combinatorial dimension

For `n` independent points of law `μ` and a countable class of functions bounded by `1`, the
expected largest deviation of a sample sum from its mean is at most `18 √n` times an entropy
integral in which the covering numbers are replaced by the combinatorial dimension. For a class of
sets of VC dimension `d` this is the optimal rate `√((d + 1) / n)`.

The proof symmetrizes, applies Dudley's entropy integral to the Rademacher sums on the sample, and
bounds the covering numbers under the empirical measure. For classes of sets these come from
Haussler's packing lemma.

## Main results

* `ProbabilityTheory.lintegral_iSup_abs_sum_sub_integral_le_of_entropy_radius`: the entropy bound
  for a class of functions with nets of bounded size on every sample.
* `ProbabilityTheory.lintegral_iSup_abs_sum_sub_integral_le_of_shatters`: the case of the
  combinatorial dimension.
* `ProbabilityTheory.exists_finset_sum_sq_indicator_sub_le`: nets of a VC class on a sample.
* `ProbabilityTheory.integrable_iSup_abs_average_indicator_sub`: the largest deviation of the
  empirical frequencies of a countable class of sets is integrable.
* `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le`: the uniform law for a class of
  sets of finite VC dimension.
* `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le_of_measureReal_le`: a smaller
  bound for a class of sets of small probability.
* `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq`: the bound of
  the order `σ √((d + 1) log (1 / σ) / n)` for sets of probability at most `σ²`, if `σ` is not too
  small.
* `ProbabilityTheory.integral_iSup_abs_sum_indicator_sub_le_of_measureReal_le_sq`: a bound for the
  counts that holds for all `σ > 0` and all sample sizes.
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

variable {X T ι : Type*} [Fintype ι] {f : T → X → ℝ} {d : ℝ → ℕ} {H : ℝ → ℝ}

/-- **Nets of a class on a sample**, in terms of the combinatorial dimension. -/
private lemma exists_finset_sum_sq_sub_le [Nonempty ι] [Nonempty T] (z : ι → X)
    (hb : ∀ t x, |f t x| ≤ 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hd : ∀ I : Finset X, Shatters (Set.range f) (ε / 34) I → #I ≤ k) :
    ∃ G : Finset T, log #G ≤ 60 * k * log (4 / ε) ∧
      ∀ s, ∃ t ∈ G, ∑ i, (f s (z i) - f t (z i)) ^ 2 ≤ Fintype.card ι * ε ^ 2 := by
  classical
  obtain ⟨G, hG, hcard, hcov⟩ := exists_finset_cover_sample_of_shatters_card_le (F := Set.range f) z
    le_rfl hε.1 (by linarith only [hε.2]) (Set.forall_mem_range.2 fun t i => hb t (z i)) hd
  choose! t ht using fun g (hg : g ∈ Set.range f) => hg
  refine ⟨G.image t, ?_, fun s => ?_⟩
  · rw [card_image_of_injOn fun g hg g' hg' h => by rw [← ht g (hG hg), h, ht g' (hG hg')]]
    exact hcard.trans_eq (by ring)
  obtain ⟨g, hg, hlt⟩ := hcov _ (Set.mem_range_self s)
  refine ⟨t g, mem_image_of_mem t hg, ?_⟩
  rw [ht g (hG hg)]
  simpa only [rpow_two, sq_abs] using hlt.le

/-- **Nets of a VC class on a sample**: for a family of sets `A t` of VC dimension at most `k` and
any `n` points, at most `(2 e / ε) ^ (2 k)` of the indicators are an `ε`-net in `L²` of the
empirical measure. -/
theorem exists_finset_sum_sq_indicator_sub_le [Nonempty ι] [Nonempty T] {A : T → Set X} {k : ℕ}
    (hvc : (Set.range A).vcDimSet ≤ k) (z : ι → X) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ G : Finset T, log #G ≤ 2 * k * log (2 * exp 1 / ε) ∧ ∀ s, ∃ t ∈ G,
      ∑ i, ((A s).indicator (1 : X → ℝ) (z i) - (A t).indicator 1 (z i)) ^ 2 ≤
        Fintype.card ι * ε ^ 2 := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨G, hG, hcard, hcov⟩ := Set.exists_finset_cover_of_vcDimSet_le
    (μ := uniformOn (Set.univ : Set ι)) (C := (fun B ↦ {i | z i ∈ B}) '' Set.range A)
    (fun _ _ ↦ MeasurableSet.of_discrete.nullMeasurableSet)
    ((Set.vcDimSet_image_setOf_le z (fun _ p ↦ p) _).trans hvc) hε hε2
  have hG' (B) (hB : B ∈ G) : ∃ t, {i | z i ∈ A t} = B := by
    obtain ⟨-, ⟨t, rfl⟩, h⟩ := hG hB
    exact ⟨t, h⟩
  choose! t ht using hG'
  refine ⟨G.image t, ?_, fun s ↦ ?_⟩
  · rwa [card_image_of_injOn fun B hB B' hB' h ↦ by rw [← ht B hB, h, ht B' hB']]
  obtain ⟨B, hB, hlt⟩ := hcov _ ⟨A s, Set.mem_range_self s, rfl⟩
  refine ⟨t B, mem_image_of_mem t hB, ?_⟩
  rw [← ht B hB, measureReal_def, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _)]
    at hlt
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_lt_iff₀' (by positivity)] at hlt
  refine le_trans (le_of_eq ?_) hlt.le
  rw [Set.Finite.toFinset_eq_toFinset, Set.toFinset_card, Fintype.card_subtype]
  rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : z i ∈ A s <;> by_cases h' : z i ∈ A (t B) <;> simp [Set.mem_symmDiff, h, h']

/-- The Rademacher sums on a fixed sample, bounded by the entropy integral up to the radius of the
class under the empirical measure. -/
private lemma sum_iSup_abs_sum_labelSign_le [DecidableEq ι] [Nonempty ι] [Countable T]
    [Nonempty T] (z : ι → X) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hfr : ∀ t, (∑ i, f t (z i) ^ 2) / Fintype.card ι ≤ r ^ 2)
    (hnet : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset T, log #G ≤ H ε ∧
      ∀ s, ∃ t ∈ G, ∑ i, (f s (z i) - f t (z i)) ^ 2 ≤ Fintype.card ι * ε ^ 2) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * f t (z i)|) ≤
      ENNReal.ofReal √(Fintype.card ι) * (9 * ∫⁻ ε in Set.Ioo (0 : ℝ) r,
        ENNReal.ofReal √(log 3 + H ε)) :=
  average_iSup_abs_sum_labelSign_mul_le_lintegral (v := fun t i => f t (z i)) hr hfr
    fun ε hε => by
      obtain ⟨G, hG, hcov⟩ := hnet ε ⟨hε.1, hε.2.trans_le hr1⟩
      exact ⟨G, hG, fun s => (hcov s).imp fun t ht =>
        ⟨ht.1, (div_le_iff₀' (by exact_mod_cast Fintype.card_pos)).2 ht.2⟩⟩

/-- The mean square of a function bounded by `1` over a sample is at most `1`. -/
private lemma sum_sq_div_le_one {g : X → ℝ} (hg : ∀ x, |g x| ≤ 1) (z : ι → X) :
    (∑ i, g (z i) ^ 2) / Fintype.card ι ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact (sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).2 (hg (z i))).trans_eq (by simp)

/-- **The uniform law from nets on the samples**, with the radius of the class under the empirical
measure `μₙ`: if for every sample at most `exp (H ε)` functions of a class bounded by `1` are an
`ε`-net in `L²(μₙ)`, then the expected largest deviation of a sum over `n` independent points from
its mean is at most `18 √n` times the mean of `∫₀ᴿ √(log 3 + H ε) dε`, where `R` is the largest norm
in `L²(μₙ)` of the functions of the class. -/
theorem lintegral_iSup_abs_sum_sub_integral_le_of_entropy_radius [Countable T] [Nonempty T]
    {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1)
    (hnet : ∀ z : ι → X, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset T, log #G ≤ H ε ∧
      ∀ s, ∃ t ∈ G, ∑ i, (f s (z i) - f t (z i)) ^ 2 ≤ Fintype.card ι * ε ^ 2) :
    ∫⁻ z, ENNReal.ofReal (⨆ t, |∑ i : ι, (f t (z i) - ∫ x, f t x ∂μ)|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      ENNReal.ofReal (18 * √(Fintype.card ι)) * ∫⁻ z,
        (∫⁻ ε in Set.Ioo (0 : ℝ) √(⨆ t, (∑ i, f t (z i) ^ 2) / Fintype.card ι),
          ENNReal.ofReal √(log 3 + H ε)) ∂Measure.pi (fun _ : ι => μ) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hle (z : ι → X) (t : T) := sum_sq_div_le_one (hb t) z
  have hr0 (z : ι → X) : 0 ≤ ⨆ t, (∑ i, f t (z i) ^ 2) / Fintype.card ι :=
    Real.iSup_nonneg fun t => by positivity
  refine (lintegral_iSup_abs_sum_sub_integral_le_two_mul μ hm hb).trans ?_
  refine (mul_le_mul_right (lintegral_mono fun z => sum_iSup_abs_sum_labelSign_le z
    (sqrt_nonneg _) (sqrt_le_one.2 (ciSup_le (hle z))) (fun t => ?_) (hnet z)) _).trans_eq ?_
  · rw [sq_sqrt (hr0 z)]
    exact le_ciSup (f := fun t => (∑ i, f t (z i) ^ 2) / Fintype.card ι)
      ⟨1, Set.forall_mem_range.2 (hle z)⟩ t
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by finiteness),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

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
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  exact lintegral_iSup_abs_sum_sub_integral_le_of_entropy_radius μ hm hb fun z ε hε =>
    exists_finset_sum_sq_sub_le z hb hε (hd ε hε)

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

/-- The entropy of a VC class is antitone in the radius. -/
private lemma antitoneOn_mul_log_div (d : ℕ) :
    AntitoneOn (fun ε : ℝ => 2 * d * log (2 * exp 1 / ε)) (Set.Ioi 0) := fun x hx y hy hxy =>
  mul_le_mul_of_nonneg_left (log_le_log (div_pos (by positivity) hy)
    (div_le_div_of_nonneg_left (by positivity) hx hxy)) (by positivity)

private lemma antitoneOn_sqrt_log_three_add_mul_log (d : ℕ) :
    AntitoneOn (fun ε : ℝ => √(log 3 + 2 * d * log (2 * exp 1 / ε))) (Set.Ioi 0) :=
  fun _ hx _ hy hxy => sqrt_le_sqrt (add_le_add_right (antitoneOn_mul_log_div d hx hy hxy) _)

private lemma log_two_mul_exp_one_div {r : ℝ} (hr : 0 < r) :
    log (2 * exp 1 / r) = log 2 + 1 - log r := by
  rw [log_div (by positivity) hr.ne', log_mul two_ne_zero (exp_pos 1).ne', log_exp]

private lemma one_le_two_mul_exp_one : 1 ≤ 2 * exp 1 := by
  linarith [one_le_exp (zero_le_one (α := ℝ))]

/-- The entropy integral of a VC class up to the radius `√u` is at most
`7 / 3 √(d + 1) u ^ (1 / 4)`. -/
private lemma lintegral_sqrt_log_le_radius (d : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫⁻ ε in Set.Ioo (0 : ℝ) √u, ENNReal.ofReal √(log 3 + 2 * d * log (2 * exp 1 / ε)) ≤
      ENNReal.ofReal (7 / 3 * √(d + 1) * √√u) := by
  rcases hu.eq_or_lt with rfl | hu0
  · simp
  obtain ⟨r, hr⟩ : ∃ r, r = √u := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ sqrt_pos.2 hu0
  have hr1 : r ≤ 1 := hr ▸ sqrt_le_one.2 hu1
  rw [← hr]
  refine (lintegral_mono_set Set.Ioo_subset_Ioc_self).trans ((lintegral_sqrt_add_mul_log_div_le
    (log_nonneg (by norm_num)) (by positivity) hr0 (hr1.trans one_le_two_mul_exp_one)).trans ?_)
  refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have h3 : log 3 ≤ 2 := (log_le_sub_one_of_pos three_pos).trans_eq (by norm_num)
  have h2 := log_two_lt_d9
  have hlog : r * (log (2 * exp 1 / r) + 1) ≤ 49 / 18 := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 hr0)) hr0.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ hr0.ne'] at h
    have h4 := mul_le_mul_of_nonneg_right hr1 (add_nonneg (log_nonneg one_le_two) zero_le_one)
    rw [log_two_mul_exp_one_div hr0]
    linarith
  have h1 : 0 ≤ log 3 + 2 * d * (log (2 * exp 1 / r) + 1) := by
    have h4 := log_nonneg ((one_le_div hr0).2 (hr1.trans one_le_two_mul_exp_one))
    have h5 := log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    positivity
  rw [mul_pow, mul_pow, mul_pow]
  rw [sq_sqrt h1, sq_sqrt (by positivity), sq_sqrt hr0.le]
  have hd := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * d by positivity)
  have hr3 := mul_le_mul hr1 h3 (log_nonneg (by norm_num)) zero_le_one
  have hd2 : r * (log 3 + 2 * d * (log (2 * exp 1 / r) + 1)) ≤ 49 / 9 * (d + 1) := by linarith
  linear_combination r * hd2

/-- The entropy integral of a VC class is at most `7 / 3 √(d + 1)`. -/
private lemma lintegral_sqrt_log_le (d : ℕ) :
    ∫⁻ ε in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal √(log 3 + 2 * d * log (2 * exp 1 / ε)) ≤
      ENNReal.ofReal (7 / 3 * √(d + 1)) := by
  simpa using lintegral_sqrt_log_le_radius d zero_le_one le_rfl

section VCClass

variable {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ] {C : Set (Set X)}

omit [IsProbabilityMeasure μ] in
/-- The largest deviation of the frequencies is the largest deviation of the sums, divided by the
size of the sample. -/
private lemma iSup_abs_average_sub_eq [Nonempty ι] (hm : ∀ A ∈ C, MeasurableSet A) (z : ι → X) :
    (⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|) =
      (⨆ A : C, |∑ i, (A.val.indicator (1 : X → ℝ) (z i) - ∫ x, A.val.indicator 1 x ∂μ)|) /
        Fintype.card ι := by
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_eq_inv_mul, Real.mul_iSup_of_nonneg (inv_nonneg.2 hn0.le)]
  refine iSup_congr fun A => ?_
  rw [← abs_of_nonneg (inv_nonneg.2 hn0.le), ← abs_mul]
  exact congrArg _ (by
    simp only [sum_sub_distrib, sum_const, card_univ, integral_indicator_one (hm _ A.property),
      nsmul_eq_mul]
    field_simp)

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
  simp only [iSup_abs_average_sub_eq μ hm]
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
          ENNReal.ofReal √(log 3 + 2 * d * log (2 * exp 1 / ε))) ∂Measure.pi (fun _ : ι => μ) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have h := lintegral_iSup_abs_sum_sub_integral_le_of_entropy_radius (ι := ι) μ
    (f := fun A : C => A.val.indicator 1) (fun A => measurable_one.indicator (hm _ A.property))
    (fun A x => by by_cases hx : x ∈ A.val <;> simp [hx]) fun z ε hε =>
      exists_finset_sum_sq_indicator_sub_le (by rwa [Subtype.range_coe]) z hε.1
        (hε.2.le.trans one_le_two)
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
`42 √((d + 1) / n)`. -/
theorem integral_iSup_abs_average_indicator_sub_le [Nonempty ι] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hvc : C.vcDimSet ≤ d) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) ≤ 42 * √((d + 1) / Fintype.card ι) := by
  have : Nonempty C := hne.to_subtype
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine integral_iSup_abs_average_le_of_lintegral_le μ hC hm (by positivity)
    ((lintegral_iSup_abs_sum_indicator_le μ hC hne hm hvc).trans ?_)
  have hbound (z : ι → X) := (lintegral_mono_set (μ := volume)
    (f := fun ε => ENNReal.ofReal √(log 3 + 2 * d * log (2 * exp 1 / ε))) (Set.Ioo_subset_Ioo_right
      (sqrt_le_one.2 (ciSup_le fun A : C => sum_indicator_div_le_one A.val z)))).trans
        (lintegral_sqrt_log_le d)
  refine (mul_le_mul_right (lintegral_mono hbound) _).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), sqrt_div (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  have hs : (√(Fintype.card ι))⁻¹ * Fintype.card ι = √(Fintype.card ι) := by
    rw [inv_mul_eq_div, div_sqrt]
  linear_combination (-42 * √(d + 1)) * hs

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

/-- **The small sets of a VC class** (van Handel, the step from Problem 7.11(b) to (c)). For a
countable class of measurable sets of VC dimension at most `d` and probability at most `δ`, the
expected largest deviation of the frequencies in a sample of size `n` from the probabilities is at
most `42 √((d + 1) / n) (δ + 42 √((d + 1) / n)) ^ (1 / 4)`. So the largest deviation, multiplied
by `√n`, is small for `δ` small, uniformly for large `n`. -/
theorem integral_iSup_abs_average_indicator_sub_le_of_measureReal_le [Nonempty ι]
    (hC : C.Countable) (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ}
    (hvc : C.vcDimSet ≤ d) {δ : ℝ} (hδ : ∀ A ∈ C, μ.real A ≤ δ) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      42 * √((d + 1) / Fintype.card ι) * √√(δ + 42 * √((d + 1) / Fintype.card ι)) := by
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
  have hMean : ∫ z, M z ∂Measure.pi (fun _ : ι => μ) ≤
      δ + 42 * √((d + 1) / Fintype.card ι) :=
    (integral_iSup_average_indicator_le μ hC hne hm hδ).trans
      (add_le_add_right (integral_iSup_abs_average_indicator_sub_le μ hC hne hm hvc) δ)
  have hroot : ∫ z, √√(M z) ∂Measure.pi (fun _ : ι => μ) ≤
      √√(δ + 42 * √((d + 1) / Fintype.card ι)) :=
    (integral_sqrt_le_sqrt_integral_of_integrable (hint hMm.sqrt (fun _ => sqrt_nonneg _)
      fun z => sqrt_le_one.2 (hM1 z)) (.of_forall fun _ => sqrt_nonneg _)).trans (sqrt_le_sqrt
        ((integral_sqrt_le_sqrt_integral_of_integrable (hint hMm hM0 hM1) (.of_forall hM0)).trans
          (sqrt_le_sqrt hMean)))
  refine integral_iSup_abs_average_le_of_lintegral_le μ hC hm (by positivity)
    ((lintegral_iSup_abs_sum_indicator_le μ hC hne hm hvc).trans ?_)
  have hbound : ∫⁻ z, (∫⁻ ε in Set.Ioo (0 : ℝ) √(M z),
      ENNReal.ofReal √(log 3 + 2 * d * log (2 * exp 1 / ε))) ∂Measure.pi (fun _ : ι => μ) ≤
        ENNReal.ofReal (7 / 3 * √(d + 1) * √√(δ + 42 * √((d + 1) / Fintype.card ι))) := by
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
    (-42 * √(d + 1) * √√(δ + 42 * (√(d + 1) / √(Fintype.card ι)))) * hs

/-- The entropy integral of a class of constant dimension `d` up to `σ > 0` is at most
`σ √(2 (d + 1) (27 / 10 + log⁺ σ⁻¹))`. -/
private lemma intervalIntegrable_and_integral_sqrt_log_le (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    IntervalIntegrable (fun ε => √(log 3 + 2 * d * log (2 * exp 1 / ε))) volume 0 σ ∧
      ∫ ε in 0..σ, √(log 3 + 2 * d * log (2 * exp 1 / ε)) ≤
        σ * √(2 * (d + 1) * (27 / 10 + log⁺ σ⁻¹)) := by
  have h3 : log 3 ≤ 2 := (log_le_sub_one_of_pos three_pos).trans_eq (by norm_num)
  have hle {u : ℝ} (hu : 0 < u) :
      √(log 3 + 2 * d * (log (2 * exp 1 / u) + 1)) ≤ √(2 * (d + 1) * (27 / 10 + log⁺ u⁻¹)) := by
    have h1 : log (2 * exp 1 / u) + 1 ≤ 27 / 10 + log⁺ u⁻¹ := by
      have h2 : log u⁻¹ ≤ log⁺ u⁻¹ := le_max_right _ _
      rw [log_inv] at h2
      rw [log_two_mul_exp_one_div hu]
      linarith [log_two_lt_d9]
    have hp : 0 ≤ log⁺ u⁻¹ := posLog_nonneg
    have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * d by positivity)
    exact sqrt_le_sqrt (by linarith)
  have hint {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :=
    intervalIntegrable_and_integral_sqrt_add_mul_log_div_le (a := log 3) (b := 2 * d)
      (c := 2 * exp 1) (log_nonneg (by norm_num)) (by positivity) hu
      (hu1.trans one_le_two_mul_exp_one)
  rcases le_total σ 1 with h | h
  · exact ⟨(hint hσ h).1, (hint hσ h).2.trans (mul_le_mul_of_nonneg_left (hle hσ) hσ.le)⟩
  -- Past `1`, the integral grows at most linearly.
  have hanti := antitoneOn_sqrt_log_three_add_mul_log d
  obtain ⟨hi, hJ⟩ := hint one_pos le_rfl
  have h1 := hanti.integral_le_add_mul_sub one_pos hi hσ.le
  have h2 := hle one_pos
  have h6 : √(log 3 + 2 * d * log (2 * exp 1 / 1)) ≤
      √(log 3 + 2 * d * (log (2 * exp 1 / 1) + 1)) :=
    sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _)
  have h7 : log⁺ σ⁻¹ = log⁺ (1 : ℝ)⁻¹ := by
    simp [posLog, log_inv, log_nonneg h]
  refine ⟨hanti.intervalIntegrable_of_le one_pos hi hσ.le, ?_⟩
  rw [h7]
  have h8 := mul_le_mul_of_nonneg_right (h6.trans h2) (sub_nonneg.2 h)
  linarith

/-- The sum of the squares of the indicators in terms of the Rademacher sums. -/
private lemma integral_iSup_sum_indicator_sq_le [DecidableEq ι] [Nonempty ι] (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {σ : ℝ} (h : ∀ A ∈ C, μ.real A ≤ σ ^ 2) :
    ∫ z : ι → X, (⨆ A : C, ∑ i, A.val.indicator (1 : X → ℝ) (z i) ^ 2)
        ∂Measure.pi (fun _ : ι => μ) ≤ Fintype.card ι * σ ^ 2 +
      2 * ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ τ : ι → Bool,
        ⨆ A : C, |∑ i, labelSign (τ i) * A.val.indicator (1 : X → ℝ) (z i)|
          ∂Measure.pi (fun _ : ι => μ) := by
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsq (A : C) (x : X) : A.val.indicator (1 : X → ℝ) x ^ 2 = A.val.indicator 1 x := by
    by_cases hx : x ∈ A.val <;> simp [hx]
  have hsym := integral_iSup_abs_sum_sub_integral_le_two_mul_average (fun _ : ι => μ)
    (f := fun (A : C) _ => A.val.indicator (1 : X → ℝ)) (F := fun _ _ => 1)
    (fun A _ => measurable_one.indicator (hm _ A.property)) (fun _ => integrable_const _)
    fun _ => .of_forall fun x A => by by_cases hx : x ∈ A.val <;> simp [hx]
  have hfreq := integral_iSup_average_indicator_le (ι := ι) μ hC hne hm h
  have hdiv (z : ι → X) : (⨆ A : C, (∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι) =
      (⨆ A : C, ∑ i, A.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι := by
    simp only [div_eq_mul_inv, Real.iSup_mul_of_nonneg (inv_nonneg.2 hn0.le)]
  simp only [iSup_abs_average_sub_eq μ hm, hdiv, integral_div] at hfreq
  rw [div_le_iff₀' hn0, mul_add, mul_div_cancel₀ _ hn0.ne'] at hfreq
  simp only [hsq]
  linarith

/-- **The small sets of a VC class, with the variance factor** (Boucheron, Lugosi and Massart,
Theorem 13.7, with other constants). For a countable class of measurable sets of VC dimension at
most `d` and probability at most `σ²`, let `q = √(2 (d + 1) (27 / 10 + log⁺ σ⁻¹))`. If
`18 q ≤ √n σ`, then the expected largest deviation of the frequencies in a sample of size `n` from
the probabilities is at most `36 σ q / √n`. This is the case of the indicators of the sets in
`ProbabilityTheory.integral_average_iSup_abs_sum_labelSign_mul_le_of_entropy`. -/
theorem integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq [Nonempty ι]
    (hC : C.Countable) (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ}
    (hvc : C.vcDimSet ≤ d) {σ : ℝ} (hσ : 0 < σ) (h : ∀ A ∈ C, μ.real A ≤ σ ^ 2)
    (hσn : 18 * √(2 * (d + 1) * (27 / 10 + log⁺ σ⁻¹)) ≤ √(Fintype.card ι) * σ) :
    ∫ z, (⨆ A : C, |(∑ i : ι, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      36 * σ * √(2 * (d + 1) * (27 / 10 + log⁺ σ⁻¹)) / √(Fintype.card ι) := by
  classical
  have : Countable C := hC.to_subtype
  have : Nonempty C := hne.to_subtype
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs0 : 0 < √(Fintype.card ι : ℝ) := sqrt_pos.2 hn0
  have hfm (A : C) (_ : ι) : Measurable (A.val.indicator (1 : X → ℝ)) :=
    measurable_one.indicator (hm _ A.property)
  have hf1 (A : C) (x : X) : |A.val.indicator (1 : X → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ A.val <;> simp [hx]
  obtain ⟨hi, hJ⟩ := intervalIntegrable_and_integral_sqrt_log_le d hσ
  set q := √(2 * (d + 1) * (27 / 10 + log⁺ σ⁻¹))
  have key := integral_average_iSup_abs_sum_labelSign_mul_le_of_entropy (fun _ : ι => μ)
    (f := fun (A : C) _ => A.val.indicator (1 : X → ℝ)) (g := fun _ _ => 1) (b := 1) (γ := 1)
    (H := fun ε => 2 * d * log (2 * exp 1 / ε)) hfm (fun _ => measurable_const) (fun A _ => hf1 A)
    (fun _ _ => le_rfl) hσ one_pos zero_le_two
    (integral_iSup_sum_indicator_sq_le μ hC hne hm h) (by simp)
    (fun z ε hε => by
      obtain ⟨G, hG, hcov⟩ := exists_finset_sum_sq_indicator_sub_le (A := fun A : C => A.val)
        (by rwa [Subtype.range_coe]) z hε.1 (hε.2.le.trans one_le_two)
      exact ⟨G, hG, fun s => (hcov s).imp fun t ht => ⟨ht.1, ht.2.trans_eq (by simp [mul_comm])⟩⟩)
    (antitoneOn_mul_log_div d) (by rwa [div_one]) (by
      rw [div_one, one_mul]
      have h1 := mul_le_mul_of_nonneg_left hσn hσ.le
      linarith)
  have hsym := integral_iSup_abs_sum_sub_integral_le_two_mul_average (fun _ : ι => μ)
    (f := fun (A : C) _ => A.val.indicator (1 : X → ℝ)) (F := fun _ _ => 1) hfm
    (fun _ => integrable_const _) fun _ => .of_forall fun x A => hf1 A x
  rw [div_one, one_mul] at key
  simp only [iSup_abs_average_sub_eq μ hm]
  rw [integral_div, div_le_div_iff₀ hn0 hs0]
  have h2 := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 36 * √(Fintype.card ι : ℝ))
  have h3 := mul_le_mul_of_nonneg_right ((hsym.trans (mul_le_mul_of_nonneg_left key
    zero_le_two)).trans (le_of_eq_of_le (by ring) h2)) hs0.le
  refine h3.trans_eq ?_
  linear_combination 36 * σ * q * mul_self_sqrt hn0.le

/-- **The small sets of a VC class for every sample size**: for a countable class of measurable sets
of VC dimension at most `d` and probability at most `σ²`, let `Q = 2 (d + 1) (27 / 10 + log⁺ σ⁻¹)`.
The expected largest deviation of the number of points of a set, among `n` independent points, from
its mean is at most `36 σ √(Q n) + 648 Q`. For a small sample the second summand is needed: with one
point the deviation is almost `1` for arbitrarily small `σ`. -/
theorem integral_iSup_abs_sum_indicator_sub_le_of_measureReal_le_sq (hC : C.Countable)
    (hne : C.Nonempty) (hm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hvc : C.vcDimSet ≤ d) {σ : ℝ}
    (hσ : 0 < σ) (h : ∀ A ∈ C, μ.real A ≤ σ ^ 2) :
    ∫ z : ι → X, (⨆ A : C, |∑ i, (A.val.indicator 1 (z i) - μ.real A.val)|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      36 * σ * √(2 * (d + 1) * (27 / 10 + log⁺ σ⁻¹)) * √(Fintype.card ι) +
        648 * (2 * (d + 1) * (27 / 10 + log⁺ σ⁻¹)) := by
  have hL : 0 ≤ log⁺ σ⁻¹ := posLog_nonneg
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [univ_eq_empty, sum_empty, abs_zero, Real.iSup_const_zero, integral_zero]
    positivity
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs0 : 0 < √(Fintype.card ι : ℝ) := sqrt_pos.2 hn0
  have hsum (z : ι → X) : ⨆ A : C, |∑ i, (A.val.indicator 1 (z i) - μ.real A.val)| =
      Fintype.card ι *
        ⨆ A : C, |(∑ i, A.val.indicator 1 (z i)) / Fintype.card ι - μ.real A.val| := by
    rw [Real.mul_iSup_of_nonneg hn0.le]
    refine iSup_congr fun A => ?_
    rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
    rw [mul_sub, mul_div_cancel₀ _ hn0.ne']
    simp
  simp only [hsum, integral_const_mul]
  set Q := 2 * (d + 1) * (27 / 10 + log⁺ σ⁻¹) with hQ
  have hQ0 : 0 < Q := by positivity
  have hq0 := sqrt_pos.2 hQ0
  have hsq := mul_self_sqrt hn0.le
  have hQsq := mul_self_sqrt hQ0.le
  rcases le_total (18 * √Q) (√(Fintype.card ι) * σ) with hc | hc
  · have h1 := integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq μ hC hne hm hvc hσ h
      hc
    rw [le_div_iff₀ hs0] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hs0.le
    rw [mul_assoc, hsq, mul_comm] at h2
    exact h2.trans (le_add_of_nonneg_right (by positivity))
  -- For a smaller sample, take the smallest radius that the condition allows.
  · set τ := 18 * √Q / √(Fintype.card ι) with hτ
    have hστ : σ ≤ τ := (le_div_iff₀' hs0).2 hc
    have hτ0 := hσ.trans_le hστ
    have hτQ : 2 * (d + 1) * (27 / 10 + log⁺ τ⁻¹) ≤ Q := by
      have h3 : log⁺ τ⁻¹ ≤ log⁺ σ⁻¹ :=
        posLog_le_posLog (by linarith [inv_nonneg.2 hτ0.le]) (by gcongr)
      rw [hQ]
      gcongr
    have hτn : √(Fintype.card ι) * τ = 18 * √Q := mul_div_cancel₀ _ hs0.ne'
    have h1 := integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq μ hC hne hm hvc hτ0
      (fun A hA => (h A hA).trans (by gcongr)) (by rw [hτn]; gcongr)
    have h4 := h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hτQ) (by positivity)) hs0.le)
    rw [le_div_iff₀ hs0] at h4
    have h2 := mul_le_mul_of_nonneg_right h4 hs0.le
    rw [mul_assoc, hsq, mul_comm] at h2
    refine h2.trans ((le_of_eq ?_).trans (le_add_of_nonneg_left (by positivity)))
    linear_combination 36 * √Q * hτn + 648 * hQsq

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

/-- Rademacher complexity from nets on the sample, for every countable subclass. -/
private lemma empiricalRademacherComplexity_le_of_entropy [Nonempty T] (hb : ∀ t x, |f t x| ≤ 1)
    {n : ℕ} (hn : 0 < n) (z : Fin n → X) (hnet : ∀ S : Set T, S.Nonempty →
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset S, log #G ≤ H ε ∧
        ∀ s : S, ∃ t ∈ G, ∑ i, (f s.val (z i) - f t.val (z i)) ^ 2 ≤ Fintype.card (Fin n) * ε ^ 2) :
    ENNReal.ofReal (empiricalRademacherComplexity f z).toReal ≤
      ENNReal.ofReal (9 / √n) * ∫⁻ ε in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal √(log 3 + H ε) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, hsc, hsne, hsup⟩ := exists_countable_iSup_labelSign_eq hb z
  have : Countable s := hsc.to_subtype
  have : Nonempty s := hsne.to_subtype
  have h := sum_iSup_abs_sum_labelSign_le (f := fun t : s => f t.val) z zero_le_one le_rfl
    (fun t => (sum_sq_div_le_one (hb t.val) z).trans_eq (one_pow 2).symm) (hnet s hsne)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set I := ∫⁻ ε in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal √(log 3 + H ε)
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

/-- **Rademacher complexity from the combinatorial dimension**: for any class of functions bounded
by `1` and any `n` points, the empirical Rademacher complexity is at most `9 / √n` times
`∫₀¹ √(log 3 + 60 d(ε) log (4 / ε)) dε`. No measurability or countability is needed. -/
theorem empiricalRademacherComplexity_le_of_shatters [Nonempty T] (hb : ∀ t x, |f t x| ≤ 1)
    (hd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Finset X,
      Shatters (Set.range f) (ε / 34) I → #I ≤ d ε) {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    ENNReal.ofReal (empiricalRademacherComplexity f z).toReal ≤
      ENNReal.ofReal (9 / √n) * ∫⁻ ε in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal √(log 3 + 60 * d ε * log (4 / ε)) :=
  empiricalRademacherComplexity_le_of_entropy hb hn z fun S hS ε hε => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty S := hS.to_subtype
    exact exists_finset_sum_sq_sub_le (f := fun t : S => f t.val) z (fun t => hb t.val) hε
      fun I hI => hd ε hε I (hI.mono (Set.range_subset_iff.2 fun t => Set.mem_range_self t.val))

/-- **The Rademacher complexity of a VC class** is at most `21 √((d + 1) / n)`. -/
theorem empiricalRademacherComplexity_indicator_le {C : Set (Set X)} (hne : C.Nonempty) {d : ℕ}
    (hvc : C.vcDimSet ≤ d) {n : ℕ} (hn : 0 < n) (z : Fin n → X) :
    (empiricalRademacherComplexity (fun A : C => A.val.indicator 1) z).toReal ≤
      21 * √((d + 1) / n) := by
  have : Nonempty C := hne.to_subtype
  have h := empiricalRademacherComplexity_le_of_entropy
    (f := fun A : C => A.val.indicator (1 : X → ℝ))
    (fun A x => by by_cases hx : x ∈ A.val <;> simp [hx]) hn z fun S hS ε hε => by
      have : Nonempty S := hS.to_subtype
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact exists_finset_sum_sq_indicator_sub_le (A := fun t : S => t.val.val)
        ((Set.vcDimSet_mono (Set.range_subset_iff.2 fun t => t.val.property)).trans hvc) z hε.1
        (hε.2.le.trans one_le_two)
  have hbound := h.trans (mul_le_mul_right (lintegral_sqrt_log_le d) _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hbound
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hbound.trans_eq (congrArg _ ?_))
  rw [sqrt_div (by positivity)]
  ring

end ProbabilityTheory
