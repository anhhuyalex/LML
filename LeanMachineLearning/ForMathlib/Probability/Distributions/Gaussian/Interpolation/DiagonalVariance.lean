/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianPrice
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Interpolation between the variances of independent Gaussian variables

Let `U` be a function with a bounded first derivative and a bounded and Lipschitz second derivative.
We compute the derivative of the mean of `U` under a product of centred Gaussian laws when the
variances move on a segment, and we compare the means at the two end points. The variances can be
zero at the end points.

## Main results

* `HasLipschitzHessian.hasDerivAt_integral_sqrt_mul`: the derivative.
* `HasLipschitzHessian.exists_integral_sqrt_mul_sub_eq`: the mean value theorem.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace HasLipschitzHessian

variable {J : Type*} [Fintype J] {U : (J → ℝ) → ℝ} {D D₂ K : ℝ≥0}

/-- The supremum norm is at most the sum of the absolute values. -/
private theorem norm_le_sum_abs (x : J → ℝ) : ‖x‖ ≤ ∑ a, |x a| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun a =>
    Finset.single_le_sum (f := fun a => |x a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

/-- A Lipschitz function grows at most linearly. -/
private theorem abs_le_abs_add_mul_sum (hU : HasLipschitzHessian D D₂ K U) (x : J → ℝ) :
    |U x| ≤ |U 0| + D * ∑ a, |x a| := by
  have h := hU.lipschitzWith_self.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h
  linarith [abs_sub_abs_le_abs_sub (U x) (U 0),
    mul_le_mul_of_nonneg_left (norm_le_sum_abs x) D.coe_nonneg]

/-- The square root of the variance on the segment from `a` to `b`. If `a = b = 0` it is constant.
-/
private theorem hasDerivAt_sqrt_affine {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun s => √(a + s * (b - a))) ((b - a) / (2 * √(a + t * (b - a)))) t ∧
      ContinuousAt (fun s => (b - a) / (2 * √(a + s * (b - a)))) t ∧
        (b - a) / (2 * √(a + t * (b - a))) * √(a + t * (b - a)) = 2⁻¹ * (b - a) := by
  have h (s : ℝ) : HasDerivAt (fun s => a + s * (b - a)) (b - a) s := by
    simpa using ((hasDerivAt_id s).mul_const (b - a)).const_add a
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    simpa using ⟨hasDerivAt_const t (0 : ℝ), continuousAt_const⟩
  · have h1 : a + t * (b - a) ≠ 0 := by
      have := ht.1
      have := ht.2
      rcases ha.eq_or_lt with rfl | ha
      · have : 0 < b := by linarith
        positivity
      · nlinarith [mul_pos (sub_pos.2 ht.2) ha, mul_nonneg ht.1.le hb]
    have h2 : √(a + t * (b - a)) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by
      nlinarith [mul_nonneg (sub_pos.2 ht.2).le ha, mul_nonneg ht.1.le hb]) h1.symm)
    refine ⟨HasDerivAt.sqrt (h t) h1, continuousAt_const.div (by fun_prop)
      (mul_ne_zero two_ne_zero h2), ?_⟩
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h2, div_eq_inv_mul]

variable {w₀ w₁ : J → ℝ} (h₀ : ∀ a, 0 ≤ w₀ a) (h₁ : ∀ a, 0 ≤ w₁ a)

local notation "γ" => Measure.pi fun _ : J => gaussianReal 0 1

include h₀ h₁

/-- **The derivative of a Gaussian mean in the variances.** Let `U` have a bounded first derivative
and a bounded and Lipschitz second derivative, and let the coordinates be independent centred
Gaussian variables with the variances `w₀ a + s (w₁ a - w₀ a)`. For `0 < t < 1` the derivative of
the mean of `U` at `s = t` is half the sum over the coordinates of `w₁ a - w₀ a` times the mean
second derivative of `U` in the coordinate `a`. The variances `w₀ a` and `w₁ a` can be zero. -/
theorem hasDerivAt_integral_sqrt_mul [DecidableEq J] (hU : HasLipschitzHessian D D₂ K U) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ z, U (fun a => √(w₀ a + s * (w₁ a - w₀ a)) * z a) ∂γ)
      (2⁻¹ * ∑ a, (w₁ a - w₀ a) *
        ∫ z, fderiv ℝ (fderiv ℝ U) (fun b => √(w₀ b + t * (w₁ b - w₀ b)) * z b)
          (Pi.single a 1) (Pi.single a 1) ∂γ) t := by
  set A : ℝ → Matrix J J ℝ := fun s => Matrix.diagonal fun a => √(w₀ a + s * (w₁ a - w₀ a)) with hA
  set A' : ℝ → Matrix J J ℝ := fun s => Matrix.diagonal fun a =>
    (w₁ a - w₀ a) / (2 * √(w₀ a + s * (w₁ a - w₀ a))) with hA'
  have hAz (s : ℝ) (z : J → ℝ) :
      (A s).mulVec z = fun a => √(w₀ a + s * (w₁ a - w₀ a)) * z a :=
    funext fun a => Matrix.mulVec_diagonal _ _ _
  have hexp (B : ℝ) (hB : 0 ≤ B) (hB' : B ≤ |U 0| + D + D₂) (x : J → ℝ) :
      B ≤ (|U 0| + D + D₂) * Real.exp (1 * ∑ a, |x a|) :=
    hB'.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hsingle (a : J) : ‖(Pi.single a 1 : J → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  simp only [← hAz]
  have hdd (l : J) (x : J → ℝ) : fderiv ℝ (fun y => fderiv ℝ U y (Pi.single l 1)) x =
      (fderiv ℝ (fderiv ℝ U) x).flip (Pi.single l 1) := by
    have := ((hU.differentiable_fderiv x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single l (1 : ℝ) : J → ℝ) x)).fderiv
    simpa using this
  refine (hasDerivAt_integral_comp_mulVec_pi_gaussianReal hU.contDiff_two
    (C := |U 0| + D + D₂) (c := 1) (fun x => ?_) (fun l x => ?_) (fun k l x => ?_)
    (A := A) (A' := A') ?_ fun l i => ?_).congr_deriv ?_
  · refine (abs_le_abs_add_mul_sum hU x).trans ?_
    have h2 := Real.add_one_le_exp (1 * ∑ a, |x a|)
    have h3 : (0 : ℝ) ≤ ∑ a, |x a| := by positivity
    have h4 := abs_nonneg (U 0)
    have h5 := D.coe_nonneg
    have h6 := D₂.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_le_mul_of_nonneg_left h2 h5,
      mul_nonneg h4 h3, mul_nonneg h6 (Real.exp_pos (1 * ∑ a, |x a|)).le]
  · refine (ContinuousLinearMap.le_of_opNorm_le _ (hU.norm_fderiv_le x) _).trans ?_
    rw [hsingle, mul_one]
    exact hexp _ D.coe_nonneg (by linarith [abs_nonneg (U 0), D₂.coe_nonneg]) x
  · rw [hdd]
    refine (hU.norm_fderiv_fderiv_apply_le x _ _).trans ?_
    rw [hsingle, hsingle, mul_one, mul_one]
    exact hexp _ D₂.coe_nonneg (by linarith [abs_nonneg (U 0), D.coe_nonneg]) x
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs l i
    rcases eq_or_ne l i with rfl | hli
    · simpa [hA, hA'] using (hasDerivAt_sqrt_affine (h₀ l) (h₁ l) hs).1
    · simpa [hA, hA', hli] using hasDerivAt_const s (0 : ℝ)
  · rcases eq_or_ne l i with rfl | hli
    · simpa [hA'] using (hasDerivAt_sqrt_affine (h₀ l) (h₁ l) ht).2.1
    · simpa [hA', hli] using continuousAt_const
  · simp only [hdd, ContinuousLinearMap.flip_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp only [hA, hA', Matrix.diagonal_apply_eq]
      rw [(hasDerivAt_sqrt_affine (h₀ a) (h₁ a) ht).2.2, mul_assoc]
    all_goals simp +contextual [hA, hA', Matrix.diagonal_apply]

/-- The mean of a Lipschitz function of independent Gaussian variables is continuous in the
variances, including the end points of the segment. -/
private theorem continuousOn_integral_sqrt_mul (hU : HasLipschitzHessian D D₂ K U) :
    ContinuousOn (fun s => ∫ z, U (fun a => √(w₀ a + s * (w₁ a - w₀ a)) * z a) ∂γ) (Icc 0 1) := by
  refine continuousOn_of_dominated (bound := fun z => |U 0| + D * ∑ a, √(w₀ a + w₁ a) * |z a|)
    (fun s _ => ?_) (fun s hs => ae_of_all _ fun z => ?_) ?_ (ae_of_all _ fun z => ?_)
  · exact (hU.differentiable.continuous.comp (by fun_prop)).aestronglyMeasurable
  · refine (abs_le_abs_add_mul_sum hU _).trans ?_
    gcongr with a
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    nlinarith [mul_nonneg hs.1 (h₀ a), mul_le_mul_of_nonneg_right hs.2 (h₁ a)]
  · have h1 (a : J) : Integrable (fun z : J → ℝ => |z a|) γ :=
      integrable_comp_eval (μ := fun _ : J => gaussianReal 0 1) (i := a) (f := fun x : ℝ => |x|)
        (TauCeti.Probability.integrable_abs_gaussianReal _ _)
    exact (integrable_const _).add
      ((integrable_finsetSum _ fun a _ => (h1 a).const_mul _).const_mul _)
  · have := hU.differentiable.continuous
    fun_prop

/-- **The mean value theorem for a change of the variances:** the difference of the Gaussian means
of `U` for the variances `w₁` and `w₀` is half the sum over the coordinates of `w₁ a - w₀ a` times
the mean second derivative of `U` in the coordinate `a`, for some variances on the segment between
`w₀` and `w₁`. -/
theorem exists_integral_sqrt_mul_sub_eq [DecidableEq J] (hU : HasLipschitzHessian D D₂ K U) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∫ z, U (fun a => √(w₁ a) * z a) ∂γ - ∫ z, U (fun a => √(w₀ a) * z a) ∂γ =
      2⁻¹ * ∑ a, (w₁ a - w₀ a) *
        ∫ z, fderiv ℝ (fderiv ℝ U) (fun b => √(w₀ b + t * (w₁ b - w₀ b)) * z b)
          (Pi.single a 1) (Pi.single a 1) ∂γ := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuousOn_integral_sqrt_mul h₀ h₁ hU) fun t ht => hU.hasDerivAt_integral_sqrt_mul h₀ h₁ ht
  exact ⟨t, ht, by simpa using h.symm⟩

end HasLipschitzHessian
