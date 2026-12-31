/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.BddAbove

/-!
# The smoothing of a convex function that is not affine

Let `f` be a convex Lipschitz function on the real line, and let `s ≠ 0`. The function
`F x = log 𝔼 exp f(x + s G)`, with a standard Gaussian variable `G`, has bounded derivatives. This
file proves that `F'' > 0` everywhere, unless `f` is affine. So `F''` is bounded below by a positive
number on every bounded interval, although `f` may be piecewise affine.

The smoothing is done in two steps with the standard deviation `s / √2`. The function `g` after the
first step is convex and has a continuous second derivative. After the second step, the second
derivative is at least a mean of `g''` for a measure that charges every open set. It is zero only if
`g'' = 0`. In this case `g` is affine. Since `f ≤ g` by Jensen's inequality, `f - g` is a convex
function that is bounded above, so it is constant, and `f` is affine.

## Main results

* `SpinGlasses.deriv_deriv_log_integral_exp_pos_of_convexOn`: the second derivative is positive.
* `SpinGlasses.exists_pos_le_deriv_deriv_log_integral_exp_of_convexOn`: the lower bounds on bounded
  intervals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {K : ℝ≥0} {s : ℝ}

/-- The smoothing of a convex Lipschitz function is convex. -/
theorem convexOn_log_integral_exp_comp_add_gaussianReal (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (s : ℝ) :
    ConvexOn ℝ univ fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1) := by
  have h := convexOn_logMeanExp (μ := gaussianReal 0 1) zero_le_one convex_univ
    (Φ := fun x y => f (x + s * y)) (fun y => by
      simpa [Function.comp_def] using hconv.translate_left (s * y))
      (fun h => absurd h one_ne_zero) fun x _ =>
        integrable_exp_mul_comp_gaussianReal_of_isBigO hf.continuous.measurable
          hf.isBigO_one_add_abs 1 x s
  simpa only [logMeanExp_one] using h

/-- A convex Lipschitz function is at most its smoothing, by Jensen's inequality. -/
theorem le_log_integral_exp_comp_add_gaussianReal (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (s x : ℝ) :
    f x ≤ Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1) := by
  have hm := hf.continuous.measurable
  have hO := hf.isBigO_one_add_abs
  have he := integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO 1 x s
  simp only [one_mul] at he
  exact hconv.le_log_integral_exp_comp_add hf.continuous
    (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul s)
    ((integral_const_mul s _).trans (by simp [integral_id_gaussianReal]))
    (integrable_comp_gaussianReal_of_isBigO hm hO x s) he

/-- **If the smoothing of a convex Lipschitz function is affine, then the function is affine.** -/
theorem exists_eq_affine_of_deriv_deriv_log_integral_exp_eq_zero (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hs : s ≠ 0)
    (h : ∀ x, deriv (deriv fun x =>
      Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) x = 0) :
    ∃ a c, ∀ x, f x = a * x + c := by
  obtain ⟨h1, h2, -⟩ := differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal
    hf.continuous.measurable hf.abs_sub_le_mul_one_add_abs_sub hs
  have hle := le_log_integral_exp_comp_add_gaussianReal hf hconv s
  set g := fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)
  set a := deriv g 0
  have hg (x : ℝ) : g x = a * x + g 0 := by
    have hd (x : ℝ) : HasDerivAt (fun x => g x - a * x) 0 x := by
      have h3 := (h1 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul a)
      rwa [is_const_of_deriv_eq_zero h2 h x 0, mul_one, sub_self] at h3
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    simp only [mul_zero, sub_zero] at this
    linarith
  have hc : ConvexOn ℝ univ fun x => f x + -a * x :=
    hconv.add ((LinearMap.mulLeft ℝ (-a)).convexOn convex_univ)
  have hb : BddAbove (range fun x => f x + -a * x) :=
    ⟨g 0, forall_mem_range.2 fun x => by linarith [hle x, hg x]⟩
  refine ⟨a, f 0, fun x => ?_⟩
  have := hc.eq_of_bddAbove hb x 0
  simp only [mul_zero, add_zero] at this
  linarith

/-- **The smoothing of a convex function that is not affine has a positive second derivative.** Let
`f` be convex and Lipschitz, and not affine. Then the second derivative of
`x ↦ log 𝔼 exp f(x + s G)` is positive everywhere for `s ≠ 0`. -/
theorem deriv_deriv_log_integral_exp_pos_of_convexOn (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hs : s ≠ 0) (hne : ¬∃ a c, ∀ x, f x = a * x + c) (x : ℝ) :
    0 < deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) x := by
  have hm := hf.continuous.measurable
  have hO := hf.isBigO_one_add_abs
  set t := s / √2
  have ht : t ≠ 0 := div_ne_zero hs (by simp)
  have hst : s ^ 2 = t ^ 2 + t ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  obtain ⟨h1, h2, h3, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hm
      hf.abs_sub_le_mul_one_add_abs_sub ht
  have hgc := convexOn_log_integral_exp_comp_add_gaussianReal hf hconv t
  have hne0 := mt (exists_eq_affine_of_deriv_deriv_log_integral_exp_eq_zero hf hconv ht) hne
  have e : (fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) =
      parisiRecursion (fun x => Real.log (∫ y, Real.exp (f (x + t * y)) ∂gaussianReal 0 1)) 1
        (fun _ => 1) fun _ => t := by
    rw [parisiRecursion_one_weight_one]
    refine funext fun x => ?_
    have h := logMeanExp_logMeanExp_comp_gaussianReal hm (t := 1) (x := x) hst
      (fun h => absurd h one_ne_zero) (integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO 1 x _)
    simpa only [logMeanExp_one] using h.symm
  rw [e]
  set g := fun x => Real.log (∫ y, Real.exp (f (x + t * y)) ∂gaussianReal 0 1)
  have hg0 (x : ℝ) : 0 ≤ deriv (deriv g) x :=
    (monotoneOn_univ.1 (hgc.monotoneOn_deriv fun x _ => h1 x)).deriv_nonneg
  have hgO := (h1.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hle := integral_deriv_deriv_le_deriv_deriv_parisiRecursion_succ h1 hD h2 hD₂ 0
    (ζ := fun _ => 1) zero_le_one (fun _ => t) x
  simp only [parisiRecursion_zero] at hle
  refine lt_of_lt_of_le ?_ hle
  have hexp := integrable_exp_mul_comp_gaussianReal_of_isBigO h1.continuous.measurable hgO 1 x t
  have := isProbabilityMeasure_tilted hexp
  have hcont : Continuous fun z => deriv (deriv g) (x + t * z) := by fun_prop
  refine (integral_nonneg fun z => hg0 _).lt_of_ne' fun h0 => hne0 fun y => ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => hg0 _)
    (.of_bound hcont.aestronglyMeasurable D₂ (.of_forall fun z => hD₂ _))).1 h0
  have h4 := congrFun (Measure.eq_of_ae_eq ((absolutelyContinuous_tilted hexp).ae_eq hae) hcont
    continuous_const) ((y - x) / t)
  simpa only [mul_div_cancel₀ _ ht, add_sub_cancel, Pi.zero_apply] using h4

/-- **The second derivative of the smoothing is bounded below by a positive number on every bounded
interval,** if `f` is convex and Lipschitz, and not affine. -/
theorem exists_pos_le_deriv_deriv_log_integral_exp_of_convexOn (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hs : s ≠ 0) (hne : ¬∃ a c, ∀ x, f x = a * x + c) (R : ℝ) :
    ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv fun x =>
      Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1)) x := by
  obtain ⟨-, -, h3, -⟩ := differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal
    hf.continuous.measurable hf.abs_sub_le_mul_one_add_abs_sub hs
  obtain ⟨κ, hκ, h⟩ := isCompact_Icc.exists_forall_le' (s := Icc (-R) R) h3.continuousOn
    fun x _ => deriv_deriv_log_integral_exp_pos_of_convexOn hf hconv hs hne x
  exact ⟨κ, hκ, fun x hx => h x (abs_le.1 hx)⟩

end SpinGlasses
