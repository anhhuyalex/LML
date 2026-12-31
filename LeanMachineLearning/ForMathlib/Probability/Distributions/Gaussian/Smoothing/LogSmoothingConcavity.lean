/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingCurvature
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingTaylor
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingDerivatives
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianSmoothedPotential
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingVariances
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAverageRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The Gaussian smoothing of a log-concave weight is concave in the overlap

Let `u` be concave, and let `P(q) = 𝔼_z log 𝔼_ξ exp u(√q z + √(ρ - q) ξ)` for `0 ≤ q < ρ`. The total
variance `ρ` is fixed, and `q` is the part of it that is outside of the logarithm. This file proves
that `P` is concave. With `f(x) = log 𝔼_ξ exp u(x + √(ρ - q) ξ)` the first derivative of `P` is
`-𝔼 f'(√q z)² / 2` and the second one is `-𝔼 (f''² - 2 f'² f'') / 2 ≤ 0`, since `f'' ≤ 0`.

The formula for the second derivative needs four derivatives of `exp u`. For a potential with only
two derivatives, `ε²` of the variance of `ξ` is used first to smooth the weight. This does not
change `P` on `[0, ρ - ε²]`.

## Main results

* `ProbabilityTheory.IsLogBoundedDerivSeq.concaveOn_integral_log_line`
* `ProbabilityTheory.concaveOn_integral_log_integral_exp_line`
* `ProbabilityTheory.integrable_and_neg_mul_le_integral_log_integral_exp`: a lower bound of `P` for
  potentials with at most linear growth.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory

local notation "a[" f ", " j "]" => gaussianAverageRatio f j

/-- The derivative along the line of constant total variance `ρ`, from inside `[0, ρ)`. -/
private theorem IsLogBoundedDerivSeq.hasDerivWithinAt_integral_log_line {f : ℕ → ℝ → ℝ} {B C : ℝ}
    (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C) {ρ q : ℝ} (hq : q ∈ Ico 0 ρ) :
    HasDerivWithinAt
      (fun q => ∫ z, Real.log (∫ ξ, f 0 (√q * z + √(ρ - q) * ξ) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1)
      (-(1 / 2) * ∫ z, a[f, 1] √(ρ - q) (√q * z) ^ 2 ∂gaussianReal 0 1) (Ico 0 ρ) q := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have ho : (fun q' : ℝ => |q' - q| ^ 2) =o[𝓝[Ico 0 ρ] q] fun q' => q' - q := by
    have h1 : (fun q' : ℝ => q' - q) =o[𝓝[Ico 0 ρ] q] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      exact (((continuous_sub_right q).tendsto' q 0 (sub_self q))).mono_left nhdsWithin_le_nhds
    simp only [sq_abs]
    simpa only [pow_two, mul_one] using
      (Asymptotics.isBigO_refl (fun q' : ℝ => q' - q) _).mul_isLittleO h1
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound (30 * C ^ 4 * 4) ?_) ho
  filter_upwards [self_mem_nhdsWithin] with q' hq'
  have h1 := (abs_integral_log_gaussian_average_sub_sub_le hC1 h (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) hq.1 hq'.1 (sub_nonneg.2 hq.2.le) (sub_nonneg.2 hq'.2.le)).1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have e : |ρ - q' - (ρ - q)| = |q' - q| := by rw [← abs_neg]; congr 1; ring
  rw [e] at h1
  refine le_of_eq_of_le (congrArg _ ?_) (h1.trans_eq (by ring))
  simp only [smul_eq_mul]
  ring

/-- **The Gaussian smoothing of a log-concave weight is concave in the overlap.** For a log-concave
weight `f 0` with four derivatives that are bounded relative to the weight, and a fixed total
variance `ρ`, the function `q ↦ 𝔼_z log 𝔼_ξ f 0 (√q z + √(ρ - q) ξ)` is concave on `[0, ρ)`. -/
theorem IsLogBoundedDerivSeq.concaveOn_integral_log_line {f : ℕ → ℝ → ℝ} {B C : ℝ}
    (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C)
    (hlog : ConcaveOn ℝ univ fun x => Real.log (f 0 x)) (ρ : ℝ) :
    ConcaveOn ℝ (Ico 0 ρ) fun q =>
      ∫ z, Real.log (∫ ξ, f 0 (√q * z + √(ρ - q) * ξ) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  have hd (q) (hq : q ∈ Ioo 0 ρ) :=
    (h.hasDerivWithinAt_integral_log_line hC1 (Ioo_subset_Ico_self hq)).hasDerivAt
      (Ico_mem_nhds hq.1 hq.2)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ico 0 ρ)
    (f' := fun q => -(1 / 2) * ∫ z, a[f, 1] √(ρ - q) (√q * z) ^ 2 ∂gaussianReal 0 1)
    (f'' := fun q => -(1 / 2) * ∫ z, ((a[f, 2] √(ρ - q) (√q * z) -
      a[f, 1] √(ρ - q) (√q * z) ^ 2) ^ 2 - 2 * a[f, 1] √(ρ - q) (√q * z) ^ 2 *
        (a[f, 2] √(ρ - q) (√q * z) - a[f, 1] √(ρ - q) (√q * z) ^ 2)) ∂gaussianReal 0 1)
    (fun q hq => (h.hasDerivWithinAt_integral_log_line hC1 hq).continuousWithinAt)
    (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
  all_goals rw [interior_Ico] at hq
  · exact (hd q hq).hasDerivWithinAt
  · exact ((h.hasDerivAt_integral_ratio_one_sq_overlap hq.1 hq.2).const_mul _).hasDerivWithinAt
  · refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) (integral_nonneg fun z => ?_)
    have h1 := (h.ratio_two_sub_sq_mem_Icc hlog (Real.sqrt_pos.2 (sub_pos.2 hq.2)).ne' (√q * z)).2
    have h2 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (sq_nonneg (a[f, 1] √(ρ - q) (√q * z)))) h1
    exact sub_nonneg.2 (h2.trans (sq_nonneg _))

/-- **The Gaussian smoothing of a concave potential is concave in the overlap.** Let `u` be concave,
bounded above and twice differentiable, with bounded derivatives. For a fixed total variance `ρ` the
function `q ↦ 𝔼_z log 𝔼_ξ exp u(√q z + √(ρ - q) ξ)` is concave on `[0, ρ)`. -/
theorem concaveOn_integral_log_integral_exp_line {u : ℝ → ℝ} (huc : ConcaveOn ℝ univ u) {U D : ℝ}
    (hU : ∀ x, u x ≤ U) (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D) (ρ : ℝ) :
    ConcaveOn ℝ (Ico 0 ρ) fun q => ∫ z, Real.log (∫ ξ, Real.exp (u (√q * z + √(ρ - q) * ξ))
      ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  have hum : Measurable fun x => Real.exp (u x) := (hu.continuous.rexp).measurable
  have hi (x c : ℝ) := integrable_exp_comp_add_gaussianReal hu.continuous.measurable hU x c
  -- the smoothed weight has four derivatives
  have key (ε : ℝ) (hε : 0 < ε) : ConcaveOn ℝ (Ico 0 (ρ - ε ^ 2)) fun q =>
      ∫ z, Real.log (∫ ξ, Real.exp (u (√q * z + √(ρ - q) * ξ)) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1 := by
    obtain ⟨K, hK, H⟩ := exists_differentiable_iteratedDeriv_and_abs_div_le_gaussian_smoothing 2
      one_le_two D hε.ne'
    obtain ⟨h0, hd, hb⟩ := H u hU
      (fun j hj => by interval_cases j <;> simpa [iteratedDeriv_one])
      (fun j hj hj2 => by
        interval_cases j
        · simpa only [iteratedDeriv_one] using hD
        · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hD₂)
    set W : ℝ → ℝ := fun x => ∫ z, Real.exp (u (x + ε * z)) ∂gaussianReal 0 1 with hW
    have hs : IsLogBoundedDerivSeq 4 (fun j => iteratedDeriv j W) (Real.exp U) K :=
      ⟨fun j hj x => by
        rw [iteratedDeriv_succ]
        exact (hd j hj x).hasDerivAt, fun x => by simpa only [iteratedDeriv_zero] using (h0 x).1,
        fun x => by simpa only [iteratedDeriv_zero] using (h0 x).2, fun j hj x => by
          have h1 := hb j hj x
          rwa [abs_div, abs_of_pos (h0 x).1, div_le_iff₀ (h0 x).1, ← iteratedDeriv_zero (f := W)]
            at h1⟩
    refine (hs.concaveOn_integral_log_line hK ?_ (ρ - ε ^ 2)).congr fun q hq => ?_
    · simp only [iteratedDeriv_zero]
      exact concaveOn_log_integral_exp_gaussianReal (F := fun p : ℝ × ℝ => u (p.2 + ε * p.1))
        (huc.comp_linearMap (LinearMap.snd ℝ ℝ ℝ + ε • LinearMap.fst ℝ ℝ ℝ)) fun x => hi x ε
    · refine integral_congr_ae (ae_of_all _ fun z => congrArg Real.log ?_)
      simp only [iteratedDeriv_zero, hW]
      refine (integrable_and_integral_comp_add_mul_prod_gaussianReal hum (x := √q * z)
        (a := √(ρ - ε ^ 2 - q)) (b := ε) (c := √(ρ - q)) ?_ (hi _ _)).2
      rw [Real.sq_sqrt (by linarith [hq.2, sq_nonneg ε]), Real.sq_sqrt (by linarith [hq.2])]
      ring
  refine ⟨convex_Ico 0 ρ, fun q hq q' hq' a b ha hb hab => ?_⟩
  have hm : 0 < ρ - max q q' := sub_pos.2 (max_lt hq.2 hq'.2)
  have hε : √((ρ - max q q') / 2) ^ 2 < ρ - max q q' := by
    rw [Real.sq_sqrt (by positivity)]
    exact half_lt_self hm
  exact (key _ (Real.sqrt_pos.2 (half_pos hm))).2
    ⟨hq.1, by linarith [le_max_left q q']⟩ ⟨hq'.1, by linarith [le_max_right q q']⟩ ha hb hab

/-- **A lower bound for the Gaussian smoothing of a potential.** If `-D (1 + |y|) ≤ u y ≤ 0`, then
`log 𝔼_ξ exp u(a z + b ξ)` is integrable in `z`, and its mean is at least `-D (1 + |a| + |b|)`. -/
theorem integrable_and_neg_mul_le_integral_log_integral_exp {u : ℝ → ℝ} {L : NNReal} {D : ℝ}
    (hL : LipschitzWith L u) (hu0 : ∀ y, u y ≤ 0) (huD : ∀ y, -D * (1 + |y|) ≤ u y) (a b : ℝ) :
    Integrable (fun z => Real.log (∫ ξ, Real.exp (u (a * z + b * ξ)) ∂gaussianReal 0 1))
        (gaussianReal 0 1) ∧
      -(D * (1 + |a| + |b|)) ≤
        ∫ z, Real.log (∫ ξ, Real.exp (u (a * z + b * ξ)) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  have hD : 0 ≤ D := by
    have h := (huD 0).trans (hu0 0)
    simp only [abs_zero, add_zero, mul_one] at h
    linarith only [h]
  have h1 (z : ℝ) : -(D * (1 + |a| * |z| + |b|)) ≤
      Real.log (∫ ξ, Real.exp (u (a * z + b * ξ)) ∂gaussianReal 0 1) := by
    refine neg_mul_le_log_integral_exp_comp_add_mul hL hD fun ξ => le_trans ?_ (huD _)
    simp only [neg_mul, neg_le_neg_iff, ← abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [abs_add_le (a * z) (b * ξ)]) hD
  have h2 (z : ℝ) := log_integral_exp_nonpos (μ := gaussianReal 0 1)
    (f := fun ξ => u (a * z + b * ξ)) (ae_of_all _ fun ξ => hu0 _)
  have hz : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := IsGaussian.integrable_id.abs
  have h3 : Integrable (fun z : ℝ => D * (1 + |a| * |z| + |b|)) (gaussianReal 0 1) :=
    (((integrable_const 1).add (hz.const_mul |a|)).add (integrable_const _)).const_mul D
  have h4 : Integrable (fun z => Real.log (∫ ξ, Real.exp (u (a * z + b * ξ)) ∂gaussianReal 0 1))
      (gaussianReal 0 1) :=
    h3.mono' (((continuous_smoothedPotential hL).1.comp (by fun_prop :
      Continuous fun z : ℝ => (a * z, b))).aestronglyMeasurable) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonpos (h2 z)]
        linarith only [h1 z])
  refine ⟨h4, le_trans ?_ (integral_mono h3.neg h4 h1)⟩
  have h5 : ∫ z : ℝ, D * (1 + |a| * |z| + |b|) ∂gaussianReal 0 1 =
      D * (1 + |b| + |a| * ∫ z : ℝ, |z| ∂gaussianReal 0 1) := by
    simp only [add_right_comm (1 : ℝ) _ |b|]
    rw [integral_const_mul, integral_add (integrable_const _) (hz.const_mul |a|),
      integral_const_mul]
    simp
  have h6 := mul_le_of_le_one_right (abs_nonneg a) integral_abs_gaussianReal_le_one
  simp only [Pi.neg_apply]
  rw [integral_neg, h5, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (by linarith only [h6]) hD

end ProbabilityTheory
