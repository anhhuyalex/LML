/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise
public import Mathlib.Analysis.Normed.Operator.Prod
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The log-mean-exponential over Gaussian noise

For a function `U`, a weight `t` and a standard deviation `δ` let
`W x = t⁻¹ log 𝔼 exp (t U(x + δ g))` with a standard Gaussian `g`, and `W x = 𝔼 U(x + δ g)` if
`t = 0`. The function `(δ ^ 2, x) ↦ W x` solves the equation `∂ₛ W = (W'' + t W' ^ 2) / 2`, which is
the Parisi equation with a constant weight. This file contains the facts that use the Gaussian law;
the derivatives in `x` hold for any noise (`LogMeanExpNoise.lean`).

## Main declarations

* `LipschitzWith.logMeanExp_comp_add_mul_gaussianReal`: `W` has the Lipschitz constant of `U`.
* `ProbabilityTheory.logMeanExp_logMeanExp_comp_gaussianReal`: the semigroup property.
* `ProbabilityTheory.map_smul_add_smul_prod_stdGaussian`: the law of a combination of two
  independent standard Gaussian vectors.
* `ProbabilityTheory.integral_id_mul_comp_tilted_gaussianReal`: Gaussian integration by parts under
  the tilted law.
* `ProbabilityTheory.hasFDerivAt_logMeanExp_gaussianReal_path`: the derivative along a path of
  functions `U r` and of standard deviations `δ r`.
* `ProbabilityTheory.hasDerivAt_logMeanExp_sqrt_gaussianReal`: the heat identity
  `∂ₛ W = ⟨U'' + t U' ^ 2⟩ / 2`.

Together with `ProbabilityTheory.deriv_deriv_logMeanExp_comp_add`, which says
`W'' + t W' ^ 2 = ⟨U'' + t U' ^ 2⟩`, the heat identity is the Parisi equation.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

/-- A Lipschitz function of a Gaussian variable is integrable. -/
theorem LipschitzWith.integrable_comp_add_mul_gaussianReal {U : ℝ → ℝ} {K : ℝ≥0}
    (hU : LipschitzWith K U) (x δ : ℝ) :
    Integrable (fun y => U (x + δ * y)) (ProbabilityTheory.gaussianReal 0 1) :=
  hU.integrable_comp ((integrable_const x).add
    (((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).const_mul δ))

/-- **The log-mean-exponential over Gaussian noise preserves Lipschitz constants.** -/
theorem LipschitzWith.logMeanExp_comp_add_mul_gaussianReal {U : ℝ → ℝ} {K : ℝ≥0}
    (hU : LipschitzWith K U) (t δ : ℝ) : LipschitzWith K fun x =>
      ProbabilityTheory.logMeanExp (fun y => U (x + δ * y))
        (ProbabilityTheory.gaussianReal 0 1) t :=
  ProbabilityTheory.lipschitzWith_logMeanExp_comp_add hU
    (fun _ x => hU.integrable_comp_add_mul_gaussianReal x δ)
    fun x => hU.integrable_exp_mul_gaussianReal t x δ

namespace ProbabilityTheory

/-- If `c ^ 2 = a ^ 2 + b ^ 2`, then `a • Y₁ + b • Y₂` has the law of `c • Z`, for independent
standard Gaussian vectors `Y₁`, `Y₂` and a standard Gaussian vector `Z`. The sign of `c` is
arbitrary. -/
theorem map_smul_add_smul_prod_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b c : ℝ} (h : c ^ 2 = a ^ 2 + b ^ 2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z => a • z.1 + b • z.2) =
      (stdGaussian E).map (c • ·) := by
  have hconv : ((stdGaussian E).prod (stdGaussian E)).map (fun z => a • z.1 + b • z.2) =
      (stdGaussian E).map (a • ·) ∗ (stdGaussian E).map (b • ·) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hconv]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  simp only [charFun_conv, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    ← Complex.exp_add]
  congr 1
  have hc : (c : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := mod_cast h
  push_cast
  simp only [mul_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast
  rw [hc]
  ring

/-- The sum of two independent centered Gaussian variables with the standard deviations `a` and `b`
is a centered Gaussian variable with the variance `a ^ 2 + b ^ 2`. -/
theorem map_mul_add_mul_prod_gaussianReal {a b c : ℝ} (h : c ^ 2 = a ^ 2 + b ^ 2) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun z => a * z.1 + b * z.2) =
      (gaussianReal 0 1).map (c * ·) := by
  simpa only [TauCeti.Probability.stdGaussian_real, smul_eq_mul] using
    map_smul_add_smul_prod_stdGaussian (E := ℝ) h

/-- The sum of two independent Gaussian vectors with independent centered coordinates: the variances
of every coordinate add up. -/
theorem map_mul_add_mul_prod_pi_gaussianReal {ι : Type*} [Fintype ι] {a b c : ι → ℝ}
    (h : ∀ i, c i ^ 2 = a i ^ 2 + b i ^ 2) :
    ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1)).map
        (fun p i => a i * p.1 i + b i * p.2 i) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map fun g i => c i * g i := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  have h2 (i : ι) : Measurable fun q : ℝ × ℝ => a i * q.1 + b i * q.2 := by fun_prop
  have h3 (i : ι) : Measurable fun y : ℝ => c i * y := by fun_prop
  rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable,
    Measure.pi_map_pi (f := fun i y => c i * y) fun i => (h3 i).aemeasurable]
  simp only [← map_mul_add_mul_prod_gaussianReal (h _)]
  exact Measure.pi_map_pi (f := fun i (q : ℝ × ℝ) => a i * q.1 + b i * q.2) fun i =>
    (h2 i).aemeasurable

/-- **The splitting of a Gaussian step.** If `F(x + c y)` is integrable for a standard Gaussian `y`
and `c ^ 2 = a ^ 2 + b ^ 2`, then `F(x + a y + b z)` is integrable for two independent standard
Gaussian variables, with the same mean. -/
theorem integrable_and_integral_comp_add_mul_prod_gaussianReal {F : ℝ → ℝ} (hF : Measurable F)
    {x a b c : ℝ} (h : c ^ 2 = a ^ 2 + b ^ 2)
    (hi : Integrable (fun y => F (x + c * y)) (gaussianReal 0 1)) :
    Integrable (fun z : ℝ × ℝ => F (x + a * z.1 + b * z.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ y, ∫ z, F (x + a * y + b * z) ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
        ∫ y, F (x + c * y) ∂gaussianReal 0 1 := by
  have hmap := map_mul_add_mul_prod_gaussianReal h
  have hm : Measurable fun y => F (x + y) := hF.comp (measurable_const_add x)
  have h1 : Integrable (fun y => F (x + y)) ((gaussianReal 0 1).map (c * ·)) :=
    (integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).2 hi
  have h2 : Integrable (fun z : ℝ × ℝ => F (x + a * z.1 + b * z.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [← hmap] at h1
    simpa only [Function.comp_def, add_assoc] using h1.comp_measurable (by fun_prop)
  refine ⟨h2, ?_⟩
  rw [← integral_prod (fun z : ℝ × ℝ => F (x + a * z.1 + b * z.2)) h2]
  have e := integral_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (φ := fun z => a * z.1 + b * z.2) (f := fun y => F (x + y)) (by fun_prop)
    hm.aestronglyMeasurable
  rw [hmap, integral_map (by fun_prop) hm.aestronglyMeasurable] at e
  simpa only [add_assoc] using e.symm

/-- **The semigroup property:** two steps with the same weight and the variances `a ^ 2` and `b ^ 2`
are one step with the variance `a ^ 2 + b ^ 2`. -/
theorem logMeanExp_logMeanExp_comp_gaussianReal {U : ℝ → ℝ} (hU : Measurable U) {t x a b c : ℝ}
    (h : c ^ 2 = a ^ 2 + b ^ 2)
    (h0 : t = 0 → Integrable (fun y => U (x + c * y)) (gaussianReal 0 1))
    (hi : Integrable (fun y => Real.exp (t * U (x + c * y))) (gaussianReal 0 1)) :
    logMeanExp (fun y => logMeanExp (fun z => U (x + a * y + b * z)) (gaussianReal 0 1) t)
      (gaussianReal 0 1) t = logMeanExp (fun y => U (x + c * y)) (gaussianReal 0 1) t := by
  have hmap := map_mul_add_mul_prod_gaussianReal h
  have hUx : AEStronglyMeasurable (fun y => U (x + y)) ((gaussianReal 0 1).map (c * ·)) :=
    (hU.comp (measurable_const_add x)).aestronglyMeasurable
  rw [logMeanExp_logMeanExp (F := fun z : ℝ × ℝ => U (x + a * z.1 + b * z.2))
    (fun ht => (integrable_and_integral_comp_add_mul_prod_gaussianReal hU h (h0 ht)).1)
    (integrable_and_integral_comp_add_mul_prod_gaussianReal (F := fun y => Real.exp (t * U y))
      (by fun_prop) h hi).1,
    ← logMeanExp_map (X := fun y => U (x + y)) (Z := (c * ·)) (by fun_prop) hUx t, ← hmap,
    logMeanExp_map (by fun_prop) (hmap ▸ hUx)]
  simp only [add_assoc]

/-- The log-mean-exponential over Gaussian noise of the identity function. -/
theorem logMeanExp_add_mul_gaussianReal (x t δ : ℝ) :
    logMeanExp (fun y => x + δ * y) (gaussianReal 0 1) t = x + t * δ ^ 2 / 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h := ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).const_mul δ
    simp only [id] at h
    rw [logMeanExp_zero, integral_add (integrable_const _) h, integral_const_mul]
    simp
  · have e : ∀ y, Real.exp (t * (x + δ * y)) = Real.exp (t * x) * Real.exp (t * δ * y) :=
      fun y => by rw [← Real.exp_add]; ring_nf
    simp only [logMeanExp_of_ne_zero ht, e, integral_const_mul,
      integral_exp_mul_gaussianReal_zero_one]
    rw [← Real.exp_add, Real.log_exp]
    field_simp

/-- **Gaussian smoothing of `cosh`:** with the weight `1`, the function `log cosh` is only shifted,
by half of the variance. -/
theorem logMeanExp_log_cosh_gaussianReal (x δ : ℝ) :
    logMeanExp (fun y => Real.log (Real.cosh (x + δ * y))) (gaussianReal 0 1) 1 =
      Real.log (Real.cosh x) + δ ^ 2 / 2 := by
  simp only [logMeanExp_one, Real.exp_log (Real.cosh_pos _), add_comm x,
    integral_cosh_mul_add_gaussianReal]
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, add_comm]

/-- One step with the weight `1` and the variance `δ ^ 2` for `log cosh` plus a constant. -/
theorem log_integral_exp_log_cosh_add_const_gaussianReal (x δ c : ℝ) :
    Real.log (∫ y, Real.exp (Real.log (Real.cosh (x + δ * y)) + c) ∂gaussianReal 0 1) =
      Real.log (Real.cosh x) + δ ^ 2 / 2 + c := by
  have h := logMeanExp_log_cosh_gaussianReal x δ
  have hL := Real.lipschitzWith_log_cosh.integrable_exp_mul_gaussianReal (m := 0) (v := 1) 1 x δ
  simp only [one_mul] at hL
  rw [logMeanExp_one] at h
  simp only [Real.exp_add, integral_mul_const]
  rw [Real.log_mul (integral_exp_pos hL).ne' (Real.exp_pos c).ne', h, Real.log_exp]

/-- **Gaussian smoothing** with the weight `1` only adds half of the variance to
`x ↦ log (2 cosh (x + h))`. -/
theorem log_integral_exp_log_two_mul_cosh_add (h : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (fun x => Real.log (∫ y, Real.exp (Real.log (2 * Real.cosh (x + √s * y + h)))
      ∂gaussianReal 0 1)) = fun x => Real.log (2 * Real.cosh (x + h)) + s / 2 := by
  funext x
  simp only [Real.log_two_mul_cosh, add_comm (Real.log 2), add_right_comm x,
    log_integral_exp_log_cosh_add_const_gaussianReal, Real.sq_sqrt hs]
  ring

section Derivatives

variable {U A : ℝ → ℝ} {D C C' : ℝ}

/-- The product of `y` and a bounded function is integrable for the law with the density
`exp (t U(x + δ y))`, up to normalization, with respect to the standard Gaussian law. -/
theorem integrable_id_mul_tilted_gaussianReal {K : ℝ≥0} (hU : LipschitzWith K U) {B : ℝ → ℝ}
    (hB : Measurable B) (hC : ∀ y, |B y| ≤ C) (t x δ : ℝ) :
    Integrable (fun y => y * B y) ((gaussianReal 0 1).tilted fun y => t * U (x + δ * y)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hUm := hU.continuous.measurable
  rw [integrable_tilted_iff (hU.integrable_exp_mul_gaussianReal t x δ)]
  refine ((((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1)
    (1 + |t| * (K * |δ|))).const_mul (Real.exp (|t| * |U x|))).const_mul C)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
  have hU1 : t * U (x + δ * y) ≤ |t| * |U x| + |t| * (K * |δ|) * |y| := by
    have h2 := hU.dist_le_mul (x + δ * y) x
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul] at h2
    have h3 : |U (x + δ * y)| ≤ |U x| + K * (|δ| * |y|) := by
      linarith [abs_sub_abs_le_abs_sub (U (x + δ * y)) (U x)]
    calc t * U (x + δ * y) ≤ |t| * |U (x + δ * y)| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |t| * (|U x| + K * (|δ| * |y|)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg t)
      _ = _ := by ring
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, abs_mul]
  calc Real.exp (t * U (x + δ * y)) * (|y| * |B y|)
      ≤ Real.exp (|t| * |U x| + |t| * (K * |δ|) * |y|) * (Real.exp |y| * C) := by
        gcongr
        · linarith [Real.add_one_le_exp |y|]
        · exact hC _
    _ = C * (Real.exp (|t| * |U x|) * Real.exp ((1 + |t| * (K * |δ|)) * |y|)) := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_add]; ring

/-- **Gaussian integration by parts under the tilted law.** For the law with the density
`exp (t U(x + δ y))`, up to normalization, with respect to the standard Gaussian law,
`⟨y A(x + δ y)⟩ = δ ⟨(A' + t U' A)(x + δ y)⟩`. -/
theorem integral_id_mul_comp_tilted_gaussianReal (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hA : Differentiable ℝ A) (hC : ∀ x, |A x| ≤ C)
    (hC' : ∀ x, |deriv A x| ≤ C') (t x δ : ℝ) :
    ∫ y, y * A (x + δ * y) ∂(gaussianReal 0 1).tilted (fun y => t * U (x + δ * y)) =
      δ * ∫ y, (deriv A (x + δ * y) + t * (deriv U (x + δ * y) * A (x + δ * y)))
        ∂(gaussianReal 0 1).tilted fun y => t * U (x + δ * y) := by
  have hL := hU.lipschitzWith_of_abs_deriv_le hD
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have he := hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) t x δ
  have hAm := hA.continuous.measurable
  have hd : ∀ z, HasDerivAt (fun z => A z * Real.exp (t * U z))
      ((deriv A z + t * (deriv U z * A z)) * Real.exp (t * U z)) z := fun z =>
    ((hA z).hasDerivAt.mul ((hU z).hasDerivAt.const_mul t).exp).congr_deriv (by ring)
  have h1 := (integrable_tilted_iff he _).1 (integrable_id_mul_tilted_gaussianReal hL
    (B := fun y => A (x + δ * y)) (by fun_prop) (fun _ => hC _) t x δ)
  have h2 : Integrable (fun y => (deriv A (x + δ * y) + t * (deriv U (x + δ * y) * A (x + δ * y))) *
      Real.exp (t * U (x + δ * y))) (gaussianReal 0 1) := by
    refine he.bdd_mul (c := C' + |t| * (D * C)) ?_ (ae_of_all _ fun y => ?_)
    · have := measurable_deriv A
      have := measurable_deriv U
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · refine (norm_add_le _ _).trans (add_le_add (hC' _) ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hD _) (hC _) (norm_nonneg _) hD0) (norm_nonneg _)
  have h := integral_id_smul_comp_affine_gaussianReal 1 hd x δ
    (h1.congr (ae_of_all _ fun y => by simp only [smul_eq_mul]; ring)) h2
  simp only [smul_eq_mul, NNReal.coe_one, one_mul] at h
  rw [integral_tilted_eq_div, integral_tilted_eq_div, ← mul_div_assoc, ← h]
  simp only [mul_assoc]

/-- The size of `U p (x + δ p y)` near a point `(p₀, x₀)`, for functions `U p` with the same
Lipschitz constant that depend on a parameter `p`. It gives dominating functions for the means over
a Gaussian `y`. -/
theorem eventually_abs_comp_add_mul_le {P : Type*} [TopologicalSpace P] {U : P → ℝ → ℝ} {δ : P → ℝ}
    {p₀ : P} {x₀ B : ℝ} {K : ℝ≥0} (hc : ContinuousAt (fun p : P × ℝ => U p.1 p.2) (p₀, x₀))
    (hU : ∀ᶠ p in 𝓝 p₀, LipschitzWith K (U p)) (hB : ∀ᶠ p in 𝓝 p₀, |δ p| ≤ B) :
    ∀ᶠ p : P × ℝ in 𝓝 (p₀, x₀), ∀ y,
      |U p.1 (p.2 + δ p.1 * y)| ≤ |U p₀ x₀| + 1 + K * (1 + B * |y|) := by
  have hfst : Tendsto Prod.fst (𝓝 (p₀, x₀)) (𝓝 p₀) := continuous_fst.tendsto (p₀, x₀)
  have hc' : ∀ᶠ p : P × ℝ in 𝓝 (p₀, x₀), |U p.1 p.2 - U p₀ x₀| < 1 :=
    Metric.continuousAt_iff'.1 hc 1 one_pos
  filter_upwards [hfst.eventually hU, hfst.eventually hB, hc'] with p h1 h3 h4 y
  have h5 := h1.dist_le_mul (p.2 + δ p.1 * y) p.2
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul] at h5
  have h6 : (K : ℝ) * (|δ p.1| * |y|) ≤ K * (B * |y|) := by gcongr
  have h7 := abs_add_three (U p.1 (p.2 + δ p.1 * y) - U p.1 p.2) (U p.1 p.2 - U p₀ x₀) (U p₀ x₀)
  rw [sub_add_sub_cancel, sub_add_cancel] at h7
  linarith [K.coe_nonneg]

/-- The tilted mean of the derivative in `hasFDerivAt_logMeanExp_gaussianReal_path`. The factor `y`
from the derivative of the standard deviation is removed by Gaussian integration by parts. -/
private theorem integral_tilted_path_derivative_eq {U V : ℝ → ℝ} {M D D₂ : ℝ}
    (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D) (hU' : Differentiable ℝ (deriv U))
    (hD₂ : ∀ x, |deriv (deriv U) x| ≤ D₂) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ M)
    (t x δ δ' : ℝ) :
    ∫ y, ((V (x + δ * y) + δ' * (y * deriv U (x + δ * y))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv U (x + δ * y) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ∂(gaussianReal 0 1).tilted (fun y => t * U (x + δ * y)) =
      (∫ y, (V (x + δ * y) + δ * δ' * (deriv (deriv U) (x + δ * y) +
          t * deriv U (x + δ * y) ^ 2))
          ∂(gaussianReal 0 1).tilted fun y => t * U (x + δ * y)) • .fst ℝ ℝ ℝ +
        (∫ y, deriv U (x + δ * y)
          ∂(gaussianReal 0 1).tilted fun y => t * U (x + δ * y)) • .snd ℝ ℝ ℝ := by
  have hL := hU.lipschitzWith_of_abs_deriv_le hD
  have hUm := measurable_deriv U
  have hUm' := measurable_deriv (deriv U)
  set ρ := (gaussianReal 0 1).tilted fun y => t * U (x + δ * y) with hρ
  have hρ1 : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_tilted (hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) t x δ)
  have hbdd : ∀ {g : ℝ → ℝ} {c : ℝ}, Measurable g → (∀ x, |g x| ≤ c) →
      Integrable (fun y => g (x + δ * y)) ρ := fun hg hc =>
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (ae_of_all _ fun _ => hc _)
  have hyU' : Integrable (fun y => y * deriv U (x + δ * y)) ρ :=
    integrable_id_mul_tilted_gaussianReal hL (B := fun y => deriv U (x + δ * y))
      (by fun_prop) (fun _ => hD _) t x δ
  have hV0 := hbdd hVm hV
  have hU2 := hbdd (g := fun z => deriv (deriv U) z + t * deriv U z ^ 2)
    (c := D₂ + |t| * D ^ 2) (by fun_prop) fun x => (abs_add_le _ _).trans (add_le_add (hD₂ x) (by
      rw [abs_mul, abs_pow]; gcongr; exact hD x))
  have ha : Integrable (fun y => V (x + δ * y) + δ' * (y * deriv U (x + δ * y))) ρ :=
    hV0.add (hyU'.const_mul _)
  rw [integral_add (ha.smul_const _) ((hbdd hUm hD).smul_const _),
    integral_smul_const, integral_smul_const,
    integral_add hV0 (hyU'.const_mul _), integral_add hV0 (hU2.const_mul _), integral_const_mul,
    integral_const_mul, integral_id_mul_comp_tilted_gaussianReal hU hD hU' hD hD₂ t x δ]
  simp only [← hρ, pow_two, mul_assoc, mul_left_comm]

/-- The bound that dominates the derivative in `hasFDerivAt_logMeanExp_gaussianReal_path`: here `u`,
`v` and `w` are the values of `U`, `V` and `U'` at a point, and `d` is the derivative of the
standard deviation. -/
private theorem norm_exp_smul_path_derivative_le {t u v w d y K M B D : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D) (hu : |u| ≤ K + D * (1 + B * |y|)) (hv : |v| ≤ M)
    (hd : |d| ≤ B) (hw : |w| ≤ D) :
    ‖Real.exp (t * u) • ((v + d * (y * w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        w • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
      (M + B * D + D) * Real.exp (|t| * (K + D)) * Real.exp ((1 + |t| * (D * B)) * |y|) := by
  have e1 : Real.exp (t * u) ≤ Real.exp (|t| * (K + D)) * Real.exp (|t| * (D * B) * |y|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    calc _ ≤ |t| * |u| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |t| * (K + D * (1 + B * |y|)) := by gcongr
      _ = _ := by ring
  have e2 : ‖(v + d * (y * w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      w • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ (M + B * D + D) * Real.exp |y| := by
    have hy : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    calc _ ≤ (M + B * (|y| * D)) * 1 + D * 1 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
          · refine mul_le_mul ((norm_add_le _ _).trans (add_le_add hv ?_))
              (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) (by positivity)
            rw [norm_mul, norm_mul]
            exact mul_le_mul hd (mul_le_mul_of_nonneg_left hw (abs_nonneg y)) (by positivity) hB
          · exact mul_le_mul hw (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) hD
      _ = M * 1 + B * D * |y| + D * 1 := by ring
      _ ≤ M * Real.exp |y| + B * D * Real.exp |y| + D * Real.exp |y| := by
          gcongr; linarith [Real.add_one_le_exp |y|]
      _ = _ := by ring
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
  calc _ ≤ _ := mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    _ = _ := by rw [add_mul 1, one_mul, Real.exp_add]; ring

/-- **The heat identity for a moving function.** Let `U r` be functions with the derivatives
`V r x` in `r` and `U' r x` in `x`, and let `δ r` be standard deviations. The function
`W r x = logMeanExp (U r (x + δ r y))` is differentiable in `(r, x)`, with
`∂ᵣ W = ⟨V + δ δ' (U'' + t U' ^ 2)⟩` and `∂ₓ W = ⟨U'⟩`, where `⟨·⟩` is the mean at `x + δ r y` for
the law with the density `exp (t U r (x + δ r y))`, up to normalization. For a constant `δ` this is
the second identity in (3.2) of the perceptron paper, and for a constant `U` it is (3.3). -/
theorem hasFDerivAt_logMeanExp_gaussianReal_path {U V : ℝ → ℝ → ℝ} {δ δ' : ℝ → ℝ} {r₀ M D D₂ : ℝ}
    (hU : ∀ᶠ r in 𝓝 r₀, ∀ x, HasFDerivAt (fun p : ℝ × ℝ => U p.1 p.2)
      (V r x • .fst ℝ ℝ ℝ + deriv (U r) x • .snd ℝ ℝ ℝ) (r, x))
    (hV : ∀ᶠ r in 𝓝 r₀, ∀ x, |V r x| ≤ M) (hD : ∀ᶠ r in 𝓝 r₀, ∀ x, |deriv (U r) x| ≤ D)
    (hU' : Differentiable ℝ (deriv (U r₀))) (hD₂ : ∀ x, |deriv (deriv (U r₀)) x| ≤ D₂)
    (hδ : ∀ᶠ r in 𝓝 r₀, HasDerivAt δ (δ' r) r) (hδ' : ContinuousAt δ' r₀) (t x₀ : ℝ) :
    HasFDerivAt
      (fun p : ℝ × ℝ => logMeanExp (fun y => U p.1 (p.2 + δ p.1 * y)) (gaussianReal 0 1) t)
      ((∫ y, (V r₀ (x₀ + δ r₀ * y) + δ r₀ * δ' r₀ * (deriv (deriv (U r₀)) (x₀ + δ r₀ * y) +
          t * deriv (U r₀) (x₀ + δ r₀ * y) ^ 2))
          ∂(gaussianReal 0 1).tilted fun y => t * U r₀ (x₀ + δ r₀ * y)) • .fst ℝ ℝ ℝ +
        (∫ y, deriv (U r₀) (x₀ + δ r₀ * y)
          ∂(gaussianReal 0 1).tilted fun y => t * U r₀ (x₀ + δ r₀ * y)) • .snd ℝ ℝ ℝ) (r₀, x₀) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD.self_of_nhds 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hV.self_of_nhds 0)
  have hfst : Tendsto Prod.fst (𝓝 (r₀, x₀)) (𝓝 r₀) := continuous_fst.tendsto (r₀, x₀)
  have hdiff : ∀ᶠ r in 𝓝 r₀, Differentiable ℝ (U r) := hU.mono fun r h x =>
    ((h x).comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))).differentiableAt
  have hL := hdiff.self_of_nhds.lipschitzWith_of_abs_deriv_le hD.self_of_nhds
  have hVm : Measurable (V r₀) := by
    have e : V r₀ = fun x => fderiv ℝ (fun p : ℝ × ℝ => U p.1 p.2) (r₀, x) (1, 0) :=
      funext fun x => by simp [(hU.self_of_nhds x).fderiv]
    rw [e]
    exact (measurable_fderiv_apply_const ℝ (fun p : ℝ × ℝ => U p.1 p.2) (1, 0)).comp
      measurable_prodMk_left
  have hUm := measurable_deriv (U r₀)
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ᶠ r in 𝓝 r₀, |δ r| ≤ B ∧ |δ' r| ≤ B := by
    refine ⟨max (|δ r₀| + 1) (|δ' r₀| + 1), by positivity, ?_⟩
    filter_upwards [hδ.self_of_nhds.continuousAt.abs.eventually_lt_const (lt_add_one _),
      hδ'.abs.eventually_lt_const (lt_add_one _)] with r h1 h2
    exact ⟨h1.le.trans (le_max_left _ _), h2.le.trans (le_max_right _ _)⟩
  have hsize := eventually_abs_comp_add_mul_le (hU.self_of_nhds x₀).continuousAt
    ((hdiff.and hD).mono fun _ h => h.1.lipschitzWith_of_abs_deriv_le h.2) (hB.mono fun _ h => h.1)
  rw [Real.coe_toNNReal D hD0] at hsize
  have hi := hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) t x₀ (δ r₀)
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.1
    (hsize.and (hfst.eventually (hU.and (hV.and (hD.and (hB.and hδ))))))
  have key := hasFDerivAt_logMeanExp_of_dominated (μ := gaussianReal 0 1) (t := t)
    (X := fun (p : ℝ × ℝ) y => U p.1 (p.2 + δ p.1 * y))
    (X' := fun p y => (V p.1 (p.2 + δ p.1 * y) +
      δ' p.1 * (y * deriv (U p.1) (p.2 + δ p.1 * y))) • .fst ℝ ℝ ℝ +
        deriv (U p.1) (p.2 + δ p.1 * y) • .snd ℝ ℝ ℝ)
    (b := fun y => (M + B * D + D) * Real.exp (|t| * (|U r₀ x₀| + 1 + D)) *
      Real.exp ((1 + |t| * (D * B)) * |y|)) hs
    ((hfst.eventually hdiff).mono fun p hp =>
      (hp.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ => hL.integrable_comp_add_mul_gaussianReal x₀ (δ r₀)) hi
    (Measurable.aestronglyMeasurable (by fun_prop))
    ((integrable_exp_mul_abs_gaussianReal _).const_mul _)
    (ae_of_all _ fun y p hp => ?_) (ae_of_all _ fun y p hp => ?_)
  · exact key.congr_fderiv (integral_tilted_path_derivative_eq hdiff.self_of_nhds hD.self_of_nhds
      hU' hD₂ hVm hV.self_of_nhds t x₀ (δ r₀) (δ' r₀))
  · obtain ⟨h1, -, h2, h3, ⟨-, h4⟩, -⟩ := hs' p hp
    exact norm_exp_smul_path_derivative_le hM0 hB0 hD0 (h1 y) (h2 _) h4 (h3 _)
  · obtain ⟨-, h1, -, -, -, h2⟩ := hs' p hp
    have hz : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 + δ p.1 * y)) _ p :=
      (hasFDerivAt_fst (p := p)).prodMk
        ((hasFDerivAt_snd (p := p)).add
          ((h2.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))).mul_const y))
    refine ((h1 (p.2 + δ p.1 * y)).comp p hz).congr_fderiv ?_
    ext <;> simp
    ring

/-- **The heat identity** (3.3) of the perceptron paper: the log-mean-exponential over Gaussian
noise with the variance `s > 0` has the derivative `⟨U'' + t U' ^ 2⟩ / 2` in `s`. -/
theorem hasDerivAt_logMeanExp_sqrt_gaussianReal (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) (hU' : Differentiable ℝ (deriv U)) {D₂ : ℝ}
    (hD₂ : ∀ x, |deriv (deriv U) x| ≤ D₂) (t x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => logMeanExp (fun y => U (x + √s * y)) (gaussianReal 0 1) t)
      ((∫ y, (deriv (deriv U) (x + √s * y) + t * deriv U (x + √s * y) ^ 2)
        ∂(gaussianReal 0 1).tilted fun y => t * U (x + √s * y)) / 2) s := by
  have h := hasFDerivAt_logMeanExp_gaussianReal_path (U := fun _ => U) (V := fun _ _ => 0)
    (δ := Real.sqrt) (δ' := fun s => 1 / (2 * √s)) (r₀ := s) (M := 0)
    (.of_forall fun r x => ((hU x).hasDerivAt.comp_hasFDerivAt (r, x)
      (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv (by simp)) (by simp) (.of_forall fun _ => hD) hU' hD₂
    ((eventually_gt_nhds hs).mono fun r hr => Real.hasDerivAt_sqrt hr.ne')
    (by fun_prop (disch := positivity)) t x
  have hp : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have h2 := h.comp_hasDerivAt (f := fun r : ℝ => (r, x)) s hp
  refine h2.congr_deriv ?_
  have hs' : √s * (1 / (2 * √s)) = 2⁻¹ := by
    have := (Real.sqrt_pos.2 hs).ne'
    field_simp
  simp only [hs', zero_add, integral_const_mul]
  simp [div_eq_inv_mul]

end Derivatives

end ProbabilityTheory
