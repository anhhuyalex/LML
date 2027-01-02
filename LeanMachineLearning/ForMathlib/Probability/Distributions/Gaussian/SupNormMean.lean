/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.CDFDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AbsoluteMaximumMean
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.IidLogSumExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearInequalities
import LeanMachineLearning.ForMathlib.Probability.MaximumDistributionFunction
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MaximumSecondMoment
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The mean of the largest absolute value of independent Gaussians

Let `g i`, `i : ι`, be independent standard Gaussians. The norm on `ι → ℝ` is the largest absolute
value, so `𝔼 max_i |g i| = ∫ g, ‖g‖`. It is at most `√(2 log (2 |ι|))`. For `|ι| ≥ 2` it is at
most `√(2 log |ι|)`, and it is asymptotic to this as `|ι| → ∞`.

## Main results

* `ProbabilityTheory.integral_norm_pi_gaussianReal_le`: the upper bound for every finite `ι`.
* `ProbabilityTheory.integral_norm_pi_gaussianReal_le_sqrt_two_mul_log`: the bound for `|ι| ≥ 2`.
* `ProbabilityTheory.tendsto_integral_norm_pi_gaussianReal_div_sqrt`: the asymptotics.
* `ProbabilityTheory.integral_norm_sq_pi_gaussianReal_le`,
  `ProbabilityTheory.tendsto_integral_norm_sq_pi_gaussianReal_div`: the second moment is at most
  `1 + 2 log (2 |ι|)`, and it is asymptotic to `2 log |ι|`.
* `ProbabilityTheory.quantile_le_integral_norm_pi_gaussianReal`: the mean is at least the quantile
  of the order `1 - 1 / (2 (|ι| + 1))`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.1(a).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 11.3.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace ProbabilityTheory

/-- The supremum norm of a real vector is the largest absolute value of a coordinate. -/
private theorem norm_eq_iSup_abs {ι : Type*} [Fintype ι] (g : ι → ℝ) : ‖g‖ = ⨆ i, |g i| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)).2
    fun i => le_ciSup (f := fun i => |g i|) (Set.finite_range _).bddAbove i)
    (Real.iSup_le (fun i => norm_le_pi_norm g i) (norm_nonneg g))

/-- The norm of a vector of independent standard Gaussians is integrable. -/
theorem integrable_norm_pi_gaussianReal (ι : Type*) [Fintype ι] :
    Integrable (fun g : ι → ℝ => ‖g‖) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (Integrable.of_eval fun i => integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)).norm

/-- **The mean of the largest absolute value of `n` independent standard Gaussians** is at most
`√(2 log (2 n))`. -/
theorem integral_norm_pi_gaussianReal_le (ι : Type*) [Fintype ι] :
    ∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      √(2 * log (2 * Fintype.card ι)) := by
  simpa using integral_norm_le_of_hasSubgaussianMGF (X := fun i (g : ι → ℝ) => g i)
    fun i => hasSubgaussianMGF_eval_pi_gaussianReal i 1

/-- **The mean of the largest absolute value of `n ≥ 2` independent standard Gaussians** is at most
`√(2 log n)`. -/
theorem integral_norm_pi_gaussianReal_le_sqrt_two_mul_log {ι : Type*} [Fintype ι]
    (hn : 2 ≤ Fintype.card ι) :
    ∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      √(2 * log (Fintype.card ι)) := by
  have h := integral_iSup_abs_le_sqrt_two_mul_log (X := fun i (g : ι → ℝ) ↦ g i)
    (fun i ↦ (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw)
    (fun i j hij ↦ (iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).indepFun hij) hn
  simpa only [norm_eq_iSup_abs] using h

/-- **The mean of the largest absolute value of `n` independent standard Gaussians is asymptotic
to `√(2 log n)`.** -/
theorem tendsto_integral_norm_pi_gaussianReal_div_sqrt {α : Type*} {l : Filter α} {κ : α → Type*}
    [∀ n, Fintype (κ n)] (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) :
    Tendsto (fun n => (∫ g : κ n → ℝ, ‖g‖ ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) /
      √(2 * log (Fintype.card (κ n)))) l (𝓝 1) := by
  have hlog : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hac, hc1⟩ := exists_between (max_lt ha one_pos)
    have hc0 : 0 < c := (le_max_right _ _).trans_lt hac
    have hP := tendsto_measureReal_forall_lt_gaussian hκ hc1
    have hlim : Tendsto (fun n => c * (1 - (Measure.pi fun _ : κ n => gaussianReal 0 1).real
        {g | ∀ i, g i < c * √(2 * log (Fintype.card (κ n)))})) l (𝓝 c) := by
      simpa using (hP.const_sub 1).const_mul c
    filter_upwards [hlim.eventually_const_lt ((le_max_left a 0).trans_lt hac),
      hlog.eventually_gt_atTop 0] with n hn hL
    have hr : 0 < √(2 * log (Fintype.card (κ n))) := by positivity
    rw [lt_div_iff₀ hr]
    refine (mul_lt_mul_of_pos_right hn hr).trans_le ?_
    have hm : MeasurableSet {g : κ n → ℝ | ∀ i, g i < c * √(2 * log (Fintype.card (κ n)))} := by
      measurability
    have hMk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g : κ n → ℝ => norm_nonneg g)
      (integrable_norm_pi_gaussianReal (κ n)) (c * √(2 * log (Fintype.card (κ n))))
    refine le_trans ?_ hMk
    rw [← probReal_compl_eq_one_sub hm, mul_right_comm]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun g hg => ?_) (by positivity)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hg ⊢
    obtain ⟨i, hi⟩ := hg
    exact hi.trans ((le_abs_self _).trans (norm_le_pi_norm g i))
  · have hlim : Tendsto (fun n => 1 + log 2 / log (Fintype.card (κ n))) l (𝓝 1) := by
      simpa using (hlog.const_div_atTop (log 2)).const_add 1
    filter_upwards [hlim.eventually_lt_const (by nlinarith : (1 : ℝ) < a ^ 2),
      hlog.eventually_gt_atTop 0, hκ.eventually_gt_atTop 0] with n hn hL hpos
    have hr : 0 < √(2 * log (Fintype.card (κ n))) := by positivity
    have hcard : (Fintype.card (κ n) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [div_lt_iff₀ hr]
    refine (integral_norm_pi_gaussianReal_le (κ n)).trans_lt ?_
    rw [Real.log_mul two_ne_zero hcard, ← Real.sqrt_sq (zero_le_one.trans ha.le),
      ← Real.sqrt_mul (sq_nonneg a)]
    refine Real.sqrt_lt_sqrt (by have := Real.log_pos one_lt_two; positivity) ?_
    rw [one_add_div hL.ne', div_lt_iff₀ hL] at hn
    linarith

/-- The square of the norm of a vector of independent standard Gaussians is integrable. -/
theorem memLp_norm_pi_gaussianReal (ι : Type*) [Fintype ι] :
    MemLp (fun g : ι → ℝ => ‖g‖) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (MemLp.of_eval fun i => (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)).norm

/-- The second moment of the largest absolute value exceeds the square of its mean by at most `1`.
This is the Gaussian Poincaré inequality for the norm, which is `1`-Lipschitz. -/
theorem integral_norm_sq_pi_gaussianReal_le_sq_add_one (ι : Type*) [Fintype ι] :
    ∫ g : ι → ℝ, ‖g‖ ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      (∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) ^ 2 + 1 := by
  have hL : LipschitzWith 1 fun x : EuclideanSpace ℝ ι => ‖x.ofLp‖ :=
    one_mul (1 : NNReal) ▸ lipschitzWith_one_norm.comp (PiLp.lipschitzWith_ofLp 2 fun _ : ι => ℝ)
  have h (f : (ι → ℝ) → ℝ) (hf : Continuous f) : ∫ x : EuclideanSpace ℝ ι, f x.ofLp
      ∂stdGaussian (EuclideanSpace ℝ ι) = ∫ g, f g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have h1 := hL.integral_sq_stdGaussian_le.2
  rwa [h (fun g => ‖g‖ ^ 2) (by fun_prop), h (fun g => ‖g‖) (by fun_prop), NNReal.coe_one,
    one_pow] at h1

/-- **The second moment of the largest absolute value of `n` independent standard Gaussians** is at
most `1 + 2 log (2 n)`. -/
theorem integral_norm_sq_pi_gaussianReal_le (ι : Type*) [Fintype ι] :
    ∫ g : ι → ℝ, ‖g‖ ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      1 + 2 * log (2 * Fintype.card ι) := by
  have h0 : 0 ≤ log (2 * Fintype.card ι) := by
    exact_mod_cast Real.log_natCast_nonneg (2 * Fintype.card ι)
  have h1 := pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _)
    (integral_norm_pi_gaussianReal_le ι) 2
  rw [Real.sq_sqrt (mul_nonneg zero_le_two h0)] at h1
  linarith [integral_norm_sq_pi_gaussianReal_le_sq_add_one ι]

/-- **The second moment of the largest absolute value of `n` independent standard Gaussians is
asymptotic to `2 log n`.** -/
theorem tendsto_integral_norm_sq_pi_gaussianReal_div {α : Type*} {l : Filter α} {κ : α → Type*}
    [∀ n, Fintype (κ n)] (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) :
    Tendsto (fun n => (∫ g : κ n → ℝ, ‖g‖ ^ 2 ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) /
      (2 * log (Fintype.card (κ n)))) l (𝓝 1) := by
  have hlog : Tendsto (fun n => 2 * log (Fintype.card (κ n))) l atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)).const_mul_atTop two_pos
  have h1 := (tendsto_integral_norm_pi_gaussianReal_div_sqrt hκ).pow 2
  have h2 := h1.add (hlog.const_div_atTop 1)
  rw [one_pow] at h1 h2
  rw [add_zero] at h2
  have hsq (n : α) (hn : 0 < 2 * log (Fintype.card (κ n))) (x : ℝ) :
      (x / √(2 * log (Fintype.card (κ n)))) ^ 2 = x ^ 2 / (2 * log (Fintype.card (κ n))) := by
    rw [div_pow, Real.sq_sqrt hn.le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [hsq n hn]
    exact div_le_div_of_nonneg_right
      (sq_integral_le_integral_sq (memLp_norm_pi_gaussianReal (κ n)).integrable_sq) hn.le
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [hsq n hn, ← add_div]
    exact div_le_div_of_nonneg_right (integral_norm_sq_pi_gaussianReal_le_sq_add_one (κ n)) hn.le

/-- The distribution function of the absolute value of a standard Gaussian at `x ≥ 0` is
`2 Φ(x) - 1`. -/
theorem cdf_map_abs_gaussianReal {x : ℝ} (hx : 0 ≤ x) :
    cdf ((gaussianReal 0 1).map fun t => |t|) x = 2 * cdf (gaussianReal 0 1) x - 1 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [Measure.cdf_map_abs_of_nonneg _ hx, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- The distribution function of the absolute value of a standard Gaussian is concave on
`[0, ∞)`. -/
theorem concaveOn_cdf_map_abs_gaussianReal :
    ConcaveOn ℝ (Set.Ici 0) (cdf ((gaussianReal 0 1).map fun t => |t|)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := (strictConvexOn_cdf_gaussianReal 0 one_ne_zero).convexOn.2 (neg_nonpos.2 hx)
    (neg_nonpos.2 hy) ha hb hab
  rw [smul_neg, smul_neg, ← neg_add] at h
  simp only [TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
  rw [cdf_map_abs_gaussianReal hx, cdf_map_abs_gaussianReal hy,
    cdf_map_abs_gaussianReal (convex_Ici 0 hx hy ha hb hab)]
  simp only [smul_eq_mul] at h ⊢
  linear_combination 2 * h + hab

/-- **A lower bound for the mean of the largest absolute value of `n` independent standard
Gaussians**: `1 - 1 / (2 (n + 1)) ≤ Φ(𝔼 max_i |g i|)`. -/
theorem one_sub_le_cdf_integral_norm_pi_gaussianReal (ι : Type*) [Fintype ι] :
    1 - 1 / (2 * (Fintype.card ι + 1)) ≤ cdf (gaussianReal 0 1)
      (∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have := (gaussianReal 0 1).nullSingletonClass_map_abs
  have hm0 : 0 ≤ ∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integral_nonneg fun _ => norm_nonneg _
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 := cdf_nonneg ((gaussianReal 0 1).map fun t => |t|)
      (∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
    rw [cdf_map_abs_gaussianReal hm0] at h1
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_add, mul_one]
    linarith
  have hmp : MeasurePreserving (fun (g : ι → ℝ) i => |g i|)
      (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Measure.pi fun _ : ι => (gaussianReal 0 1).map fun t => |t|) :=
    measurePreserving_pi (f := fun _ t => |t|) _ _ fun _ => ⟨by fun_prop, rfl⟩
  have key := one_sub_le_cdf_integral_iSup_pi (ι := ι) (ν := (gaussianReal 0 1).map fun t => |t|)
    isClosed_Ici
    ((ae_map_iff (by fun_prop) measurableSet_Ici).2 (ae_of_all _ fun t => abs_nonneg t))
    concaveOn_cdf_map_abs_gaussianReal
    ((integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2
      ((memLp_id_gaussianReal 1).integrable le_rfl).abs)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (Measurable.iSup measurable_pi_apply).aestronglyMeasurable] at key
  simp only [← norm_eq_iSup_abs] at key
  rw [cdf_map_abs_gaussianReal hm0] at key
  have h2 : 1 / (2 * ((Fintype.card ι : ℝ) + 1)) = 1 / (Fintype.card ι + 1) / 2 := by
    rw [div_div, mul_comm]
  rw [h2]
  linarith

/-- The mean of the largest absolute value of `n` independent standard Gaussians is at least the
Gaussian quantile of the order `1 - 1 / (2 (n + 1))`. -/
theorem quantile_le_integral_norm_pi_gaussianReal (ι : Type*) [Fintype ι] :
    (gaussianReal 0 1).quantile (1 - 1 / (2 * (Fintype.card ι + 1))) ≤
      ∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h1 : 1 / (2 * ((Fintype.card ι : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [(Fintype.card ι).cast_nonneg (α := ℝ)]
  have h2 : 0 < 1 / (2 * ((Fintype.card ι : ℝ) + 1)) := by positivity
  exact (Measure.quantile_le_iff _ (sub_pos.2 h1) (sub_lt_self 1 h2)).2
    (one_sub_le_cdf_integral_norm_pi_gaussianReal ι)

end ProbabilityTheory
