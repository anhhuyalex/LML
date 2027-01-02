/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Concentration.EntropyMethod.T1
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TendstoEventuallyMem
import LeanMachineLearning.ForMathlib.Probability.SanovLowerBound
import LeanMachineLearning.ForMathlib.Probability.WassersteinEntropyInequality
import TauCeti.Probability.Concentration.EntropyMethod.BobkovGotze

/-!
# Dimension free concentration and the quadratic transportation inequality

Gozlan's theorem: for a probability measure `μ` on a Polish space, the inequality
`W₂ (ν, μ) ^ 2 ≤ 2 σ² D (ν ‖ μ)` for every probability measure `ν` is equivalent to Gaussian
concentration of the functions of `n` independent samples of `μ` which are `1`-Lipschitz for the
Euclidean product distance, with constants which do not depend on `n`.

The transportation inequality passes to the powers of `μ`, where it implies `T₁` and hence
concentration by the Bobkov–Götze theorem. Conversely, the distance `W₂` from the empirical measure
of `n` samples to `μ` is a Lipschitz function of the samples, and Sanov's theorem bounds from below
the probability that it is large.

## Main results

* `MeasureTheory.memLp_of_measureReal_add_le_le_exp`: a nonnegative function with a Gaussian upper
  tail has finite moments of all orders.
* `TauCeti.wassersteinEDist_empiricalMeasureOfFintype_le`: the quadratic Wasserstein distance of
  two empirical measures is at most the root mean square distance of the samples.
* `TauCeti.isOpen_setOf_lt_wassersteinEDist`: being far from a measure is a weakly open condition.
* `ProbabilityTheory.sq_wassersteinEDist_le_mul_klDiv_of_forall_measureReal_le`: dimension free
  concentration implies the quadratic transportation inequality.
* `ProbabilityTheory.tfae_quadratic_transport_dimension_free_concentration`: Gozlan's theorem.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 4.31.
* N. Gozlan, *A characterization of dimension free concentration in terms of transportation
  inequalities*, Annals of Probability 37 (2009).
-/

open Filter Finset InformationTheory MeasureTheory
open Real (exp sqrt)
open TauCeti (wassersteinEDist)
open TauCeti.Probability (empiricalMeasureOfFintype)
open scoped ENNReal NNReal Topology

public section

namespace MeasureTheory

/-- A nonnegative function whose upper tail, above some level `m`, is at most Gaussian has finite
moments of all orders. -/
theorem memLp_of_measureReal_add_le_le_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {X : α → ℝ} (hX : AEMeasurable X μ) (h0 : 0 ≤ᵐ[μ] X) {C m σ : ℝ}
    (hσ : σ ≠ 0)
    (h : ∀ t, 0 ≤ t → μ.real {a | m + t ≤ X a} ≤ C * exp (-t ^ 2 / (2 * σ ^ 2)))
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp X p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.2 ⟨hX.aestronglyMeasurable, measure_lt_top _ _⟩
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp hX.aestronglyMeasurable).2 ?_)
  set K := max C (μ.real Set.univ) * exp (m ^ 2 / (2 * σ ^ 2))
  have hK : 0 ≤ K := mul_nonneg (measureReal_nonneg.trans (le_max_right _ _)) (Real.exp_pos _).le
  have htail : ∀ t : ℝ, 0 < t →
      μ.real {a | t ≤ X a} ≤ K * exp (-(1 / (4 * σ ^ 2)) * t ^ 2) := by
    intro t ht
    rw [mul_assoc, ← Real.exp_add]
    have hσ2 : 0 < σ ^ 2 := by positivity
    rcases le_or_gt m t with hmt | htm
    · have h1 := h (t - m) (sub_nonneg.2 hmt)
      rw [add_sub_cancel] at h1
      refine h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (measureReal_nonneg.trans (le_max_right _ _)))
      have h2 : m ^ 2 / (2 * σ ^ 2) + -(1 / (4 * σ ^ 2)) * t ^ 2 - -(t - m) ^ 2 / (2 * σ ^ 2) =
        (t - 2 * m) ^ 2 / (4 * σ ^ 2) := by ring
      rw [← sub_nonneg, h2]
      positivity
    · refine (measureReal_mono (Set.subset_univ _)).trans ((le_max_right C _).trans
        (le_mul_of_one_le_right (measureReal_nonneg.trans (le_max_right _ _))
          (Real.one_le_exp ?_)))
      have h2 : m ^ 2 / (2 * σ ^ 2) + -(1 / (4 * σ ^ 2)) * t ^ 2 =
        (2 * m ^ 2 - t ^ 2) / (4 * σ ^ 2) := by ring
      rw [h2]
      exact div_nonneg (by nlinarith only [ht, htm]) (by positivity)
  have hint : IntegrableOn (fun t : ℝ => K * (t ^ (p.toReal - 1) * exp (-(1 / (4 * σ ^ 2)) *
      t ^ 2))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (by linarith)).const_mul K
  have hcongr : ∫⁻ a, ‖X a‖ₑ ^ p.toReal ∂μ = ∫⁻ a, ENNReal.ofReal (X a ^ p.toReal) ∂μ := by
    refine lintegral_congr_ae (h0.mono fun a ha => ?_)
    change ‖X a‖ₑ ^ p.toReal = ENNReal.ofReal (X a ^ p.toReal)
    rw [Real.eNorm_of_nonneg ha, ENNReal.ofReal_rpow_of_nonneg ha hq.le]
  rw [hcongr, lintegral_rpow_eq_lintegral_meas_le_mul μ h0 hX hq]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans_lt hint.setLIntegral_lt_top)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (htail t ht)
    (Real.rpow_nonneg (le_of_lt ht) _)).trans_eq (by ring))

end MeasureTheory

namespace TauCeti

open Probability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X]

/-- The quadratic Wasserstein distance between the empirical measures of two populations with the
same index type is at most the root mean square of the distances between their members. -/
theorem wassersteinEDist_empiricalMeasureOfFintype_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (x y : κ → X) :
    wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure X) (empiricalMeasureOfFintype y) ≤
      ENNReal.ofReal (sqrt ((∑ i, dist (x i) (y i) ^ 2) / Fintype.card κ)) := by
  set π : Measure (X × X) := (empiricalMeasureOfFintype fun i => (x i, y i) : Measure (X × X))
  have hπ : IsCoupling π (empiricalMeasureOfFintype x : Measure X)
      (empiricalMeasureOfFintype y) := by
    constructor
    · exact congrArg ProbabilityMeasure.toMeasure
        (map_empiricalMeasureOfFintype measurable_fst fun i => (x i, y i))
    · exact congrArg ProbabilityMeasure.toMeasure
        (map_empiricalMeasureOfFintype measurable_snd fun i => (x i, y i))
  refine (wassersteinEDist_le hπ 2).trans_eq ?_
  have hsum : ∫⁻ z, ‖edist z.1 z.2‖ₑ ^ (2 : ℝ) ∂π =
      ENNReal.ofReal ((∑ i, dist (x i) (y i) ^ 2) / Fintype.card κ) := by
    have hm : Measurable fun z : X × X => ‖edist z.1 z.2‖ₑ ^ (2 : ℝ) :=
      measurable_edist.eNorm.pow_const _
    have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
    simp only [π, empiricalMeasureOfFintype_toMeasure, lintegral_finsetSum_measure,
      lintegral_smul_measure, lintegral_dirac' _ hm, smul_eq_mul, ← mul_sum]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_inv_of_pos hc]
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [eNorm_eq_self, edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aestronglyMeasurable, ENNReal.toReal_ofNat, hsum]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]

/-- On a Polish space the measures at Wasserstein distance greater than `t` from a given one form a
weakly open set. -/
theorem isOpen_setOf_lt_wassersteinEDist {X : Type*} [PseudoEMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) (ν : ProbabilityMeasure X) (t : ℝ≥0∞) :
    IsOpen {ρ : ProbabilityMeasure X | t < wassersteinEDist p (ρ : Measure X) ν} :=
  ((lowerSemicontinuous_wassersteinEDist p).comp (Continuous.prodMk_left ν)).isOpen_preimage t

end TauCeti

namespace ProbabilityTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

/-- A finite second moment bounds the Wasserstein distance from every empirical measure. -/
private lemma wassersteinEDist_empiricalMeasureOfFintype_ne_top {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) {κ : Type*} [Fintype κ]
    [Nonempty κ] (x : κ → X) :
    wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure X) μ ≠ ∞ := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  have hdirac : (empiricalMeasureOfFintype (fun _ : κ => x₀) : Measure X) = Measure.dirac x₀ := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, sum_const, card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_smul]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two _
      (empiricalMeasureOfFintype (fun _ : κ => x₀) : Measure X) _)
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (TauCeti.wassersteinEDist_empiricalMeasureOfFintype_le x _)
  · rw [hdirac]
    exact (TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ μ).1 hx₀

/-- The distance from the empirical measure to `μ` is Lipschitz in the samples, with constant
`n ^ (-1 / 2)` for the Euclidean product distance. -/
private lemma abs_sub_toReal_wassersteinEDist_le {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {κ : Type*} [Fintype κ] [Nonempty κ] (x y : κ → X) :
    |(wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure X) μ).toReal -
        (wassersteinEDist 2 (empiricalMeasureOfFintype y : Measure X) μ).toReal| ≤
      sqrt ((∑ i, dist (x i) (y i) ^ 2) / Fintype.card κ) := by
  have key (x y : κ → X) :
      (wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure X) μ).toReal ≤
        (wassersteinEDist 2 (empiricalMeasureOfFintype y : Measure X) μ).toReal +
          sqrt ((∑ i, dist (x i) (y i) ^ 2) / Fintype.card κ) := by
    have h := (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two
      (empiricalMeasureOfFintype x : Measure X) (empiricalMeasureOfFintype y : Measure X) μ).trans
      (add_le_add_left (TauCeti.wassersteinEDist_empiricalMeasureOfFintype_le x y) _)
    have hy := wassersteinEDist_empiricalMeasureOfFintype_ne_top hμ y
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hy⟩) h
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hy, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      add_comm] at this
  have hxy := key x y
  have hyx := key y x
  simp only [dist_comm (y _)] at hyx
  exact abs_sub_le_iff.2 ⟨by linarith only [hxy], by linarith only [hyx]⟩

omit [BorelSpace X] [PolishSpace X] in
/-- Concentration for functions of `n + 1` samples which are `(n + 1) ^ (-1 / 2)`-Lipschitz. -/
private lemma measureReal_le_of_forall_lipschitz {μ : Measure X} {C σ : ℝ}
    (h : ∀ (n : ℕ) (f : (Fin n → X) → ℝ),
      (∀ x y, |f x - f y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2)) → ∀ t, 0 ≤ t →
        (Measure.pi fun _ : Fin n => μ).real
            {x | (∫ y, f y ∂Measure.pi fun _ : Fin n => μ) + t ≤ f x} ≤
          C * exp (-t ^ 2 / (2 * σ ^ 2)))
    (n : ℕ) (g : (Fin (n + 1) → X) → ℝ)
    (hg : ∀ x y, |g x - g y| ≤ sqrt ((∑ i, dist (x i) (y i) ^ 2) / (n + 1 : ℕ))) {u : ℝ}
    (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin (n + 1) => μ).real
        {x | (∫ y, g y ∂Measure.pi fun _ : Fin (n + 1) => μ) + u ≤ g x} ≤
      C * exp (-((n + 1 : ℕ) * u ^ 2) / (2 * σ ^ 2)) := by
  set r := sqrt ((n + 1 : ℕ) : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Nat.cast_pos.2 n.succ_pos)
  have hf (x y : Fin (n + 1) → X) :
      |r * g x - r * g y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2) := by
    rw [← mul_sub, abs_mul, abs_of_pos hr0, mul_comm]
    refine (le_div_iff₀ hr0).1 ((hg x y).trans_eq ?_)
    rw [hr, Real.sqrt_div' _ (Nat.cast_nonneg _)]
  have hmain := h (n + 1) (fun x => r * g x) hf (r * u) (mul_nonneg hr0.le hu)
  have hset : {x : Fin (n + 1) → X |
        (∫ y, r * g y ∂Measure.pi fun _ : Fin (n + 1) => μ) + r * u ≤ r * g x} =
      {x | (∫ y, g y ∂Measure.pi fun _ : Fin (n + 1) => μ) + u ≤ g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, integral_const_mul, ← mul_add]
    exact mul_le_mul_iff_right₀ hr0
  rwa [hset, mul_pow, hr, Real.sq_sqrt (Nat.cast_nonneg _)] at hmain

omit [PolishSpace X] in
/-- Gaussian concentration of the distance to a point gives a finite second moment. -/
private lemma hasFiniteMoment_two_of_forall_lipschitz {μ : Measure X} [IsProbabilityMeasure μ]
    {C σ : ℝ} (hσ : 0 < σ)
    (h : ∀ (n : ℕ) (f : (Fin n → X) → ℝ),
      (∀ x y, |f x - f y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2)) → ∀ t, 0 ≤ t →
        (Measure.pi fun _ : Fin n => μ).real
            {x | (∫ y, f y ∂Measure.pi fun _ : Fin n => μ) + t ≤ f x} ≤
          C * exp (-t ^ 2 / (2 * σ ^ 2))) : TauCeti.HasFiniteMoment 2 μ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀⟩ := this
  have hf (x y : Fin 1 → X) :
      |dist x₀ (x 0) - dist x₀ (y 0)| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2) := by
    rw [Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, dist_comm x₀, dist_comm x₀]
    exact abs_dist_sub_le _ _ _
  have hmeas : Measurable (dist x₀) := (continuous_const.dist continuous_id).measurable
  have hmp : MeasurePreserving (fun x : Fin 1 → X => x 0) (Measure.pi fun _ => μ) μ :=
    measurePreserving_eval (fun _ : Fin 1 => μ) 0
  have hmem : MemLp (dist x₀) 2 μ := by
    refine memLp_of_measureReal_add_le_le_exp (C := C) hmeas.aemeasurable
      (.of_forall fun _ => dist_nonneg)
      (m := ∫ y : Fin 1 → X, dist x₀ (y 0) ∂Measure.pi fun _ => μ) hσ.ne'
      (fun t ht => ?_) ENNReal.ofNat_ne_top
    refine le_of_eq_of_le ?_ (h 1 (fun x => dist x₀ (x 0)) hf t ht)
    exact (hmp.measureReal_preimage
      (measurableSet_le measurable_const hmeas).nullMeasurableSet).symm
  refine TauCeti.hasFiniteMoment_def.2 ⟨x₀, ?_⟩
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  refine (eLpNorm_congr_eNorm_ae (g := dist x₀) measurable_edist_right.aestronglyMeasurable
    hmeas.aestronglyMeasurable (.of_forall fun y => ?_)).trans_lt
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hmem)
  rw [eNorm_eq_self, Real.eNorm_of_nonneg dist_nonneg, edist_dist]

/-- Under Gaussian concentration, the mean distance from the empirical measure to `μ` tends to
`0`. -/
private lemma eventually_integral_toReal_wassersteinEDist_le {μ : Measure X}
    [IsProbabilityMeasure μ] {C σ : ℝ} (hσ : 0 < σ)
    (h : ∀ (n : ℕ) (f : (Fin n → X) → ℝ),
      (∀ x y, |f x - f y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2)) → ∀ t, 0 ≤ t →
        (Measure.pi fun _ : Fin n => μ).real
            {x | (∫ y, f y ∂Measure.pi fun _ : Fin n => μ) + t ≤ f x} ≤
          C * exp (-t ^ 2 / (2 * σ ^ 2)))
    (hμ : TauCeti.HasFiniteMoment 2 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (∫ x : Fin (n + 1) → X,
      (wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure X) μ).toReal
        ∂Measure.pi fun _ => μ) ≤ η := by
  set g : ∀ n : ℕ, (Fin (n + 1) → X) → ℝ := fun n x =>
    (wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure X) μ).toReal with hg
  have hone : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin (n + 1) => μ) {x | g n x ≤ η / 2})
      atTop (𝓝 1) := by
    refine tendsto_pi_measure_of_ae_eventually_mem μ (N := fun n => n + 1) ?_
    have hlln := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae
      (P := Measure.infinitePi fun _ : ℕ => μ) (Y := fun i ω => ω i)
      (μ := ⟨μ, inferInstance⟩) (p := 2) two_ne_zero ENNReal.ofNat_ne_top hμ
      (iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id)
      (fun i => ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).map_eq⟩)
    filter_upwards [hlln] with ω hω
    filter_upwards [hω.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hη))] with n hn
    rw [TauCeti.Probability.empiricalMeasure_eq_empiricalMeasureOfFintype] at hn
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hη).le hn
  have hzero : Tendsto (fun n : ℕ => C * exp (-((n + 1 : ℕ) * (η / 2) ^ 2) / (2 * σ ^ 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((η / 2) ^ 2 / (2 * σ ^ 2))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, neg_div, mul_div_assoc]
  have hreal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hone
  filter_upwards [hreal.eventually_const_lt (show (1 / 2 : ℝ) < (1 : ℝ≥0∞).toReal by norm_num),
    hzero.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn hn0
  refine le_of_not_gt fun hm => ?_
  have hlip (x y : Fin (n + 1) → X) :
      |(-g n x) - -g n y| ≤ sqrt ((∑ i, dist (x i) (y i) ^ 2) / (n + 1 : ℕ)) := by
    have h1 := abs_sub_toReal_wassersteinEDist_le hμ x y
    rw [Fintype.card_fin] at h1
    rwa [neg_sub_neg, abs_sub_comm]
  have hle := measureReal_le_of_forall_lipschitz h n (fun x => -g n x) hlip (half_pos hη).le
  have hsub : {x | g n x ≤ η / 2} ⊆
      {x | (∫ y, -g n y ∂Measure.pi fun _ : Fin (n + 1) => μ) + η / 2 ≤ -g n x} := fun x hx => by
    change g n x ≤ η / 2 at hx
    change η < ∫ y, g n y ∂Measure.pi fun _ : Fin (n + 1) => μ at hm
    rw [Set.mem_ofPred_eq, integral_neg]
    linarith only [hx, hm]
  exact absurd (hn.trans_le ((measureReal_mono hsub).trans hle)) (not_lt.2 hn0.le)

/-- Under Gaussian concentration no threshold above `√(2 σ² D)` lies below `W₂ (ν, μ)`: by Sanov's
theorem the empirical measure would be that far from `μ` too often. -/
private lemma not_lt_of_toReal_lt_wassersteinEDist {μ : Measure X} [IsProbabilityMeasure μ]
    {C σ : ℝ} (hσ : 0 < σ)
    (h : ∀ (n : ℕ) (f : (Fin n → X) → ℝ),
      (∀ x y, |f x - f y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2)) → ∀ t, 0 ≤ t →
        (Measure.pi fun _ : Fin n => μ).real
            {x | (∫ y, f y ∂Measure.pi fun _ : Fin n => μ) + t ≤ f x} ≤
          C * exp (-t ^ 2 / (2 * σ ^ 2)))
    (hμ : TauCeti.HasFiniteMoment 2 μ) (ν : Measure X) [IsProbabilityMeasure ν]
    (hD : klDiv ν μ ≠ ∞) {t : ℝ} (hat : sqrt (2 * σ ^ 2 * (klDiv ν μ).toReal) < t) :
    ¬ ENNReal.ofReal t < wassersteinEDist 2 ν μ := by
  intro htW
  set D := (klDiv ν μ).toReal with hDdef
  set a := sqrt (2 * σ ^ 2 * D) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  set η := (t - a) / 2 with hη
  have hη0 : 0 < η := half_pos (sub_pos.2 hat)
  set r := (t - η) ^ 2 / (2 * σ ^ 2) with hr
  have hDr : D < r := by
    have h1 : a ^ 2 < (t - η) ^ 2 :=
      pow_lt_pow_left₀ (by linarith only [hη, hat]) ha0 two_ne_zero
    rw [ha, Real.sq_sqrt (by positivity)] at h1
    rw [hr, lt_div_iff₀ (by positivity), mul_comm]
    exact h1
  set ν' : ProbabilityMeasure X := ⟨ν, ‹_›⟩ with hν'
  set O : Set (ProbabilityMeasure X) :=
    {ρ | ENNReal.ofReal t < wassersteinEDist 2 (ρ : Measure X) μ} with hO
  have hOopen : IsOpen O := TauCeti.isOpen_setOf_lt_wassersteinEDist 2 ⟨μ, ‹_›⟩ _
  have hhalf := (tendsto_pi_empiricalMeasure_mem_of_mem_nhds
    (hOopen.mem_nhds (show ν' ∈ O from htW)))
    |>.eventually_const_le (show (1 / 2 : ℝ≥0∞) < 1 by norm_num)
  have hlow := eventually_exp_le_pi_of_klDiv_ne_top hD (tendsto_add_atTop_nat 1)
    (δ := 1 / 2) (by norm_num) hhalf (half_pos (sub_pos.2 hDr))
  have hbig : ∀ᶠ n : ℕ in atTop, C < exp ((n + 1 : ℕ) * ((r - D) / 2)) :=
    (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const (half_pos (sub_pos.2 hDr)))).eventually_gt_atTop C
  obtain ⟨n, hn, hmean, hC⟩ := (hlow.and
    ((eventually_integral_toReal_wassersteinEDist_le hσ h hμ hη0).and hbig)).exists
  have hlip (x y : Fin (n + 1) → X) := abs_sub_toReal_wassersteinEDist_le hμ x y
  simp only [Fintype.card_fin] at hlip
  have hle := measureReal_le_of_forall_lipschitz h n _ hlip (u := t - η)
    (by linarith only [hη, hat, ha0])
  have hsub : {x : Fin (n + 1) → X | empiricalMeasureOfFintype x ∈ O} ⊆
      {x | (∫ y : Fin (n + 1) → X, (wassersteinEDist 2
          (empiricalMeasureOfFintype y : Measure X) μ).toReal ∂Measure.pi fun _ => μ) + (t - η) ≤
        (wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure X) μ).toReal} := fun x hx => by
    have hx' := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith only [hat, ha0])
      (wassersteinEDist_empiricalMeasureOfFintype_ne_top hμ x)).1 hx
    rw [Set.mem_ofPred_eq]
    linarith only [hx', hmean]
  have hfinal : exp (-((n + 1 : ℕ) * (D + (r - D) / 2))) ≤
      C * exp (-((n + 1 : ℕ) * (t - η) ^ 2) / (2 * σ ^ 2)) :=
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hn).trans
      ((measureReal_mono hsub).trans hle)
  refine hC.not_ge (le_of_mul_le_mul_right ?_ (Real.exp_pos (-((n + 1 : ℕ) * r))))
  rw [← Real.exp_add]
  refine le_of_eq_of_le (congrArg exp (by ring)) (hfinal.trans_eq (congrArg _ (congrArg exp ?_)))
  rw [hr]
  ring

/-- The main direction of Gozlan's theorem (van Handel, Theorem 4.31): dimension free Gaussian
concentration of Lipschitz functions of independent samples of `μ` implies the quadratic
transportation inequality
`W₂ (ν, μ) ^ 2 ≤ 2 σ² D (ν ‖ μ)`. No moment or integrability assumption on `μ` is needed. -/
theorem sq_wassersteinEDist_le_mul_klDiv_of_forall_measureReal_le (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C σ : ℝ} (hσ : 0 < σ)
    (h : ∀ (n : ℕ) (f : (Fin n → X) → ℝ),
      (∀ x y, |f x - f y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2)) → ∀ t, 0 ≤ t →
        (Measure.pi fun _ : Fin n => μ).real
            {x | (∫ y, f y ∂Measure.pi fun _ : Fin n => μ) + t ≤ f x} ≤
          C * exp (-t ^ 2 / (2 * σ ^ 2))) :
    wassersteinEDist 2 ν μ ^ 2 ≤ ENNReal.ofReal (2 * σ ^ 2) * klDiv ν μ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hμ : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_two_of_forall_lipschitz hσ h
  rcases eq_or_ne (klDiv ν μ) ∞ with hD | hD
  · rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  refine le_of_not_gt fun hlt => ?_
  set D := (klDiv ν μ).toReal with hDdef
  set a := sqrt (2 * σ ^ 2 * D) with ha
  have haW : ENNReal.ofReal a < wassersteinEDist 2 ν μ := by
    refine (ENNReal.pow_lt_pow_left_iff two_ne_zero).1 ?_
    rwa [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hD]
  obtain ⟨b, hab, hbW⟩ := exists_between haW
  have hbtop : b ≠ ∞ := ne_top_of_lt hbW
  have hat : a < b.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg _) hbtop).1 hab
  refine not_lt_of_toReal_lt_wassersteinEDist hσ h hμ ν hD hat ?_
  rwa [ENNReal.ofReal_toReal hbtop]

/-- Under the `T₁` inequality for the law of `n` independent samples, with the Euclidean product
distance, Lipschitz functions of the samples have Gaussian tails. -/
private lemma measureReal_add_le_le_exp_of_satisfiesT1 {ι : Type*} [Fintype ι] {μ : Measure X}
    [IsProbabilityMeasure μ] {v : ℝ≥0}
    (h : TauCeti.SatisfiesT1 ((Measure.pi fun _ : ι => μ).map (WithLp.toLp 2)) v)
    {f : (ι → X) → ℝ} (hf : ∀ x y, |f x - f y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2)) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ).real {x | (∫ y, f y ∂Measure.pi fun _ : ι => μ) + t ≤ f x} ≤
      exp (-t ^ 2 / (2 * v)) := by
  let e := MeasurableEquiv.toLp 2 (ι → X)
  have he : MeasurePreserving e (Measure.pi fun _ : ι => μ)
      ((Measure.pi fun _ : ι => μ).map (WithLp.toLp 2)) := e.measurable.measurePreserving _
  have : IsProbabilityMeasure ((Measure.pi fun _ : ι => μ).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2 inferInstance
  have : StandardBorelSpace (PiLp 2 fun _ : ι => X) := e.symm.standardBorelSpace
  let g : PiLp 2 (fun _ : ι => X) → ℝ := fun x => f x.ofLp
  have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, PiLp.dist_eq_sum (by norm_num)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] using hf x.ofLp y.ofLp
  have htail := (h.hasSubgaussianMGF hg
    (h.hasFiniteMoment.integrable_of_lipschitzWith hg)).measure_ge_le ht
  refine le_of_eq_of_le ?_ htail
  rw [← he.integral_comp' g, measureReal_def, measureReal_def, ← he.measure_preimage_equiv]
  refine congrArg (fun s => ((Measure.pi fun _ : ι => μ) s).toReal) (Set.ext fun x => ?_)
  exact (le_sub_iff_add_le').symm

/-- **Gozlan's theorem** (van Handel, Theorem 4.31). For a probability measure `μ` on a Polish
space and `σ > 0` the following are equivalent: the quadratic transportation inequality for `μ`;
the inequality `T₁` for every power of `μ`, with the Euclidean product distance and the same
constant; and Gaussian concentration of the Lipschitz functions of `n` independent samples, with
constants which do not depend on `n`. No moment assumption is needed. -/
theorem tfae_quadratic_transport_dimension_free_concentration (μ : Measure X)
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hσ : 0 < σ) :
    List.TFAE [
      ∀ ν : Measure X, IsProbabilityMeasure ν →
        wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (σ : ℝ≥0∞) ^ 2 * klDiv ν μ,
      ∀ n : ℕ, TauCeti.SatisfiesT1 ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) (σ ^ 2),
      ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → X) → ℝ),
        (∀ x y, |f x - f y| ≤ sqrt (∑ i, dist (x i) (y i) ^ 2)) → ∀ t, 0 ≤ t →
          (Measure.pi fun _ : Fin n => μ).real
              {x | (∫ y, f y ∂Measure.pi fun _ : Fin n => μ) + t ≤ f x} ≤
            C * exp (-t ^ 2 / (2 * σ ^ 2))] := by
  tfae_have 1 → 2 := fun h n =>
    TauCeti.satisfiesT1_of_forall_sq_wassersteinEDist_two_le fun ν _ _ => by
      have := TauCeti.wassersteinEDist_rpow_map_toLp_pi_le (ι := Fin n) (X := fun _ => X) (p := 2)
        ENNReal.ofNat_ne_top (P := fun _ => μ) (c := 2 * (σ : ℝ≥0∞) ^ 2)
        (by simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using fun _ => h) ν
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.coe_pow] using this
  tfae_have 2 → 3 := fun h => ⟨1, fun n f hf t ht => by
    simpa only [one_mul, NNReal.coe_pow] using
      measureReal_add_le_le_exp_of_satisfiesT1 (h n) hf ht⟩
  tfae_have 3 → 1 := fun ⟨C, h⟩ ν _ => by
    refine (sq_wassersteinEDist_le_mul_klDiv_of_forall_measureReal_le μ ν (σ := (σ : ℝ))
      (NNReal.coe_pos.2 hσ) h).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_ofNat, ENNReal.coe_pow]
  tfae_finish

end ProbabilityTheory

end
