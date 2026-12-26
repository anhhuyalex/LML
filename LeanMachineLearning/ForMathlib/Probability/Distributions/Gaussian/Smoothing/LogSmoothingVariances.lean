/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
import LeanMachineLearning.ForMathlib.Analysis.Convex.SquareDiv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingCurvature
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingTaylor

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAverageRatio
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Gaussian smoothing of a log-concave weight as a function of the two variances

Let `f` be a bounded log-concave weight and `A(q, v) = 𝔼_z log 𝔼_ξ f(√q z + √v ξ)`. This file
proves two properties of `A` in the variances `q` and `v`.

* On the line `v = ρ - q`, the function `v² 𝔼_z a₁² - q` is nonincreasing in `q`, where `a₁` is the
  logarithmic derivative of `𝔼_ξ f(y + √v ξ)` at `y = √q z`. Here `-𝔼_z a₁² / 2` is the derivative
  of `A` along the line.
* On the ray `√q = c v`, the function `A + log v / 2` is concave in `v`, by the Prékopa–Leindler
  inequality.

## Main results

* `ProbabilityTheory.IsLogBoundedDerivSeq.antitoneOn_sq_mul_integral_ratio_one_sq_sub`
* `ProbabilityTheory.IsLogBoundedDerivSeq.concaveOn_integral_log_ray`
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {f : ℕ → ℝ → ℝ} {B C : ℝ}

namespace IsLogBoundedDerivSeq

local notation "a[" f ", " j "]" => gaussianAverageRatio f j

/-- The second logarithmic derivative of the Gaussian smoothing of a log-concave weight lies between
`-1 / s²` and `0`. -/
theorem ratio_two_sub_sq_mem_Icc (h : IsLogBoundedDerivSeq 4 f B C)
    (hlog : ConcaveOn ℝ univ fun x => Real.log (f 0 x)) {s : ℝ} (hs : s ≠ 0) (y : ℝ) :
    a[f, 2] s y - a[f, 1] s y ^ 2 ∈ Icc (-(1 / s ^ 2)) 0 := by
  have hm : Measurable (f 0) := (h.continuous (by norm_num)).measurable
  let L (x : ℝ) : ℝ := Real.log (∫ ξ, f 0 (x + s * ξ) ∂gaussianReal 0 1)
  have e : (fun x => Real.log (∫ ξ, Real.exp (Real.log (f 0 (x + s * ξ))) ∂gaussianReal 0 1)) =
      L := by simp only [Real.exp_log (h.pos _), L]
  have d1 : deriv L = a[f, 1] s := funext fun x => (h.hasDerivAt_log s x).deriv
  have d2 : deriv (deriv L) y = a[f, 2] s y - a[f, 1] s y ^ 2 := by
    rw [d1, (h.hasDerivAt_ratio (j := 1) (by norm_num) s y).deriv]
    ring
  rw [← d2]
  constructor
  · rw [← e]
    exact neg_one_div_sq_le_deriv_deriv_log_integral_exp_comp_add_gaussianReal hm.log
      (U := Real.log B) (fun x => Real.log_le_log (h.pos x) (h.le x)) hs y
  · have hc : ConcaveOn ℝ univ L := by
      rw [← e]
      refine concaveOn_log_integral_exp_gaussianReal
        (F := fun p : ℝ × ℝ => Real.log (f 0 (p.2 + s * p.1)))
        (hlog.comp_linearMap (LinearMap.snd ℝ ℝ ℝ + s • LinearMap.fst ℝ ℝ ℝ)) fun x => ?_
      simpa only [Real.exp_log (h.pos _)] using h.integrable s x
    have hanti : Antitone (deriv L) := fun x x' hx =>
      hc.antitoneOn_deriv (fun x _ => (h.hasDerivAt_log s x).differentiableAt) (mem_univ x)
        (mem_univ x') hx
    exact hanti.deriv_nonpos

/-- The estimate of the derivative of `(ρ - q)² 𝔼 (a 1)²` along the line of constant total variance,
where `v = ρ - q` and `t = √q`. -/
private theorem sq_mul_integral_sub_le_one (h : IsLogBoundedDerivSeq 4 f B C)
    (hlog : ConcaveOn ℝ univ fun x => Real.log (f 0 x)) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    v ^ 2 * (∫ z, ((a[f, 2] √v (t * z) - a[f, 1] √v (t * z) ^ 2) ^ 2 -
        2 * a[f, 1] √v (t * z) ^ 2 * (a[f, 2] √v (t * z) - a[f, 1] √v (t * z) ^ 2))
          ∂gaussianReal 0 1) -
      2 * v * ∫ z, a[f, 1] √v (t * z) ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
  have hd (y : ℝ) := h.ratio_two_sub_sq_mem_Icc hlog (Real.sqrt_pos.2 hv).ne' y
  simp only [Real.sq_sqrt hv.le] at hd
  have i1 := h.integrable_ratio_sq (j := 1) (by norm_num) √v t
  have id' := (h.integrable_ratio (j := 2) (by norm_num) √v t).sub i1
  have bd (z : ℝ) : ‖a[f, 2] √v (t * z) - a[f, 1] √v (t * z) ^ 2‖ ≤ 1 / v :=
    _root_.abs_le.2 ⟨(hd _).1, (hd _).2.trans (by positivity)⟩
  have i2 : Integrable (fun z => (a[f, 2] √v (t * z) - a[f, 1] √v (t * z) ^ 2) ^ 2 -
      2 * a[f, 1] √v (t * z) ^ 2 * (a[f, 2] √v (t * z) - a[f, 1] √v (t * z) ^ 2))
        (gaussianReal 0 1) := by
    refine ((id'.bdd_mul id'.aestronglyMeasurable (ae_of_all _ bd)).sub
      ((i1.const_mul 2).mul_bdd id'.aestronglyMeasurable (ae_of_all _ bd))).congr
        (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i2.const_mul _) (i1.const_mul _)]
  refine (integral_mono ((i2.const_mul _).sub (i1.const_mul _)) (integrable_const (1 : ℝ))
    fun z => ?_).trans_eq (by simp)
  have hz := hd (t * z)
  simp only [Pi.sub_apply]
  generalize a[f, 2] √v (t * z) - a[f, 1] √v (t * z) ^ 2 = d at hz ⊢
  have h1 : -1 ≤ v * d := by
    have := mul_le_mul_of_nonneg_left hz.1 hv.le
    rwa [mul_neg, mul_one_div_cancel hv.ne'] at this
  have h2 : v * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le hz.2
  have h3 := mul_nonneg (mul_nonneg hv.le (sq_nonneg (a[f, 1] √v (t * z))))
    (by linarith only [h1] : 0 ≤ 1 + v * d)
  nlinarith only [h1, h2, h3]

/-- The mean of `(a 1)²` is continuous along the line of constant total variance. -/
private theorem continuousOn_integral_ratio_one_sq (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C)
    (ρ : ℝ) : ContinuousOn
      (fun q => ∫ z, a[f, 1] √(ρ - q) (√q * z) ^ 2 ∂gaussianReal 0 1) (Ico 0 ρ) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (60 * C ^ 4).toNNReal) fun q hq q' hq' =>
    ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  refine (abs_integral_log_gaussian_average_sub_sub_le hC1 h (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) hq'.1 hq.1 (sub_nonneg.2 hq'.2.le) (sub_nonneg.2 hq.2.le)).2.1.trans_eq ?_
  rw [show ρ - q - (ρ - q') = -(q - q') by ring, abs_neg]
  ring

/-- **The square of the variance times the mean squared derivative grows at most like the
overlap.** For a log-concave weight and a fixed total variance `ρ`, the function
`q ↦ (ρ - q)² 𝔼 a₁(√(ρ - q), √q z)² - q` is nonincreasing on `[0, ρ)`. -/
theorem antitoneOn_sq_mul_integral_ratio_one_sq_sub (h : IsLogBoundedDerivSeq 4 f B C)
    (hC1 : 1 ≤ C) (hlog : ConcaveOn ℝ univ fun x => Real.log (f 0 x)) (ρ : ℝ) :
    AntitoneOn (fun q => (ρ - q) ^ 2 *
      (∫ z, a[f, 1] √(ρ - q) (√q * z) ^ 2 ∂gaussianReal 0 1) - q) (Ico 0 ρ) := by
  have hd {q : ℝ} (hq : q ∈ Ioo 0 ρ) := (((((hasDerivAt_id q).const_sub ρ).pow 2).mul
    (h.hasDerivAt_integral_ratio_one_sq_overlap hq.1 hq.2)).sub (hasDerivAt_id q))
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 ρ)
    (((by fun_prop : Continuous fun q : ℝ => (ρ - q) ^ 2).continuousOn.mul
      (h.continuousOn_integral_ratio_one_sq hC1 ρ)).sub continuousOn_id) (fun q hq => ?_)
    fun q hq => ?_
  · rw [interior_Ico] at hq
    exact (hd hq).differentiableAt.differentiableWithinAt
  rw [interior_Ico] at hq
  refine ((hd hq).deriv).trans_le (le_of_eq_of_le ?_
    (sub_nonpos.2 (h.sq_mul_integral_sub_le_one hlog (sub_pos.2 hq.2) √q)))
  simp only [id, Pi.pow_apply]
  push_cast
  ring

end IsLogBoundedDerivSeq

/-- The Gaussian average with the variance `v > 0` as an integral for the Lebesgue measure, with the
normalization `√v` moved to the left. -/
private theorem log_integral_gaussianReal_add_log_eq {g : ℝ → ℝ} (h0 : ∀ x, 0 < g x)
    (hi : ∀ y {v : ℝ}, 0 < v → Integrable fun x => Real.exp (Real.log (g (y + x)) - x ^ 2 / v / 2))
    {v : ℝ} (hv : 0 < v) (y : ℝ) :
    Real.log (∫ ξ, g (y + √v * ξ) ∂gaussianReal 0 1) + Real.log v / 2 =
      Real.log (∫ x, Real.exp (Real.log (g (y + x)) - x ^ 2 / v / 2)) -
        Real.log (2 * Real.pi) / 2 := by
  have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hmap : (gaussianReal 0 1).map (√v * ·) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hv.le, hv.le]
  have e1 : ∫ ξ, g (y + √v * ξ) ∂gaussianReal 0 1 =
      (√(2 * Real.pi * v))⁻¹ * ∫ x, Real.exp (Real.log (g (y + x)) - x ^ 2 / v / 2) := by
    rw [← integral_const_mul]
    have h := (Homeomorph.mulLeft₀ √v (Real.sqrt_pos.2 hv).ne').measurableEmbedding.integral_map
      (μ := gaussianReal 0 1) fun x => g (y + x)
    simp only [Homeomorph.coe_mulLeft₀] at h
    rw [← h, hmap, integral_gaussianReal_eq_integral_smul hv']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, Real.coe_toNNReal _ hv.le]
    have e2 : -(x ^ 2 / v / 2) = -x ^ 2 / (2 * v) := by ring
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (h0 _), e2]
    ring
  have e3 : Real.log (√(2 * Real.pi * v))⁻¹ = -((Real.log (2 * Real.pi) + Real.log v) / 2) := by
    rw [Real.log_inv, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hv.ne']
  rw [e1, Real.log_mul (by positivity) (integral_exp_pos (hi y hv)).ne', e3]
  ring

/-- A bounded positive weight times a Gaussian density is integrable. -/
private theorem integrable_exp_log_sub_sq_div {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 < g x)
    (hB : ∀ x, g x ≤ B) (y : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable fun x => Real.exp (Real.log (g (y + x)) - x ^ 2 / v / 2) := by
  have h := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * v))).bdd_mul (c := B)
    (f := fun x => g (y + x)) (hg.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 _).le]; exact hB _)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (h0 _)]
  congr 2
  field_simp

/-- Concavity along rays for a fixed value `z` of the outer Gaussian variable. -/
private theorem concaveOn_log_integral_gaussianReal_ray {g : ℝ → ℝ} (hg : Measurable g)
    (h0 : ∀ x, 0 < g x) (hB : ∀ x, g x ≤ B) (hlog : ConcaveOn ℝ univ fun x => Real.log (g x))
    (c z : ℝ) : ConcaveOn ℝ (Ioi 0) fun v =>
      Real.log (∫ ξ, g (c * v * z + √v * ξ) ∂gaussianReal 0 1) + Real.log v / 2 := by
  have hi (y : ℝ) {v : ℝ} (hv : 0 < v) := integrable_exp_log_sub_sq_div hg h0 hB y hv
  have hF : ConcaveOn ℝ (univ ×ˢ Ioi 0) fun p : ℝ × ℝ =>
      Real.log (g (c * p.2 * z + p.1)) - p.1 ^ 2 / p.2 / 2 := by
    have h1 := (hlog.comp_linearMap ((c * z) • LinearMap.snd ℝ ℝ ℝ + LinearMap.fst ℝ ℝ ℝ)).subset
      (subset_univ (univ ×ˢ Ioi 0)) (convex_univ.prod (convex_Ioi 0))
    refine (h1.sub ((convexOn_sq_div (𝕜 := ℝ)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))).congr
      fun p _ => ?_
    simp only [Function.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Pi.sub_apply, smul_eq_mul]
    rw [show c * z * p.2 = c * p.2 * z by ring]
    ring
  refine ((concaveOn_log_integral_exp_of_prod volume hF fun v hv => hi (c * v * z) hv).add_const
    (-(Real.log (2 * Real.pi) / 2))).congr fun v hv => ?_
  simp only [log_integral_gaussianReal_add_log_eq h0 hi hv, Pi.add_apply, sub_eq_add_neg]

/-- **Concavity along rays.** For a log-concave weight, `A(c² v², v) + log v / 2` is a concave
function of the variance `v > 0`. -/
theorem IsLogBoundedDerivSeq.concaveOn_integral_log_ray (h : IsLogBoundedDerivSeq 4 f B C)
    (hlog : ConcaveOn ℝ univ fun x => Real.log (f 0 x)) (c : ℝ) :
    ConcaveOn ℝ (Ioi 0) fun v => (∫ z, Real.log (∫ ξ, f 0 (c * v * z + √v * ξ) ∂gaussianReal 0 1)
      ∂gaussianReal 0 1) + Real.log v / 2 := by
  have row (z : ℝ) := concaveOn_log_integral_gaussianReal_ray
    (h.continuous (by norm_num)).measurable h.pos h.le hlog c z
  have hi (v : ℝ) : Integrable (fun z => Real.log (∫ ξ, f 0 (c * v * z + √v * ξ)
      ∂gaussianReal 0 1) + Real.log v / 2) (gaussianReal 0 1) :=
    (h.integrable_log √v (c * v)).add (integrable_const _)
  have e (v : ℝ) : (∫ z, Real.log (∫ ξ, f 0 (c * v * z + √v * ξ) ∂gaussianReal 0 1)
      ∂gaussianReal 0 1) + Real.log v / 2 = ∫ z, (Real.log (∫ ξ, f 0 (c * v * z + √v * ξ)
        ∂gaussianReal 0 1) + Real.log v / 2) ∂gaussianReal 0 1 := by
    rw [integral_add (h.integrable_log √v (c * v)) (integrable_const _)]
    simp
  simp only [e]
  refine ⟨convex_Ioi 0, fun v hv w hw a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi v).const_mul a) ((hi w).const_mul b)]
  exact integral_mono (((hi v).const_mul a).add ((hi w).const_mul b)) (hi _) fun z => by
    simpa only [smul_eq_mul] using (row z).2 hv hw ha hb hab

end ProbabilityTheory
