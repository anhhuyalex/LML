/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CdfAnalytic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MulOneSubCdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Activation functions for neural networks

This file gives one shared definition of the scalar activations used in the neural-network chapter.
The definitions are independent of any particular network representation.  In particular, the
threshold activation is only claimed to be measurable: it is discontinuous at the origin.

The GELU is defined as `x * Φ(x)`, where `Φ` is the distribution function `cdf (gaussianReal 0 1)`
of the standard normal law; `gelu_eq_erf` is the formula with Tau Ceti's error function
`TauCeti.Real.erf`.  The leaky ReLU with slope `a` on the negative side is `piecewiseLinear 1 a`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter

open scoped NNReal

namespace NeuralNetwork

/-- The threshold (Heaviside) activation, with value one at the origin. -/
noncomputable abbrev threshold (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- The defining formula of `threshold`, for rewriting. -/
theorem threshold_def (x : ℝ) : threshold x = if 0 ≤ x then 1 else 0 := rfl

/-- The rectified linear unit. -/
noncomputable abbrev relu (x : ℝ) : ℝ := max x 0

/-- The defining formula of `relu`, for rewriting. -/
theorem relu_def (x : ℝ) : relu x = max x 0 := rfl

/-- The softplus activation. -/
def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

/-- The defining formula of `softplus`, for rewriting. -/
theorem softplus_def (x : ℝ) :
    softplus x =
      Real.log (1 + Real.exp x) := rfl

/-- The SWISH activation. -/
def swish (x : ℝ) : ℝ := x * Real.sigmoid x

/-- The defining formula of `swish`, for rewriting. -/
theorem swish_def (x : ℝ) :
    swish x =
      x * Real.sigmoid x := rfl

/-- The exact Gaussian error linear unit, `x ↦ x Φ(x)`, where `Φ` is the distribution function of
the standard normal law. -/
def gelu (x : ℝ) : ℝ := x * cdf (gaussianReal 0 1) x

/-- The defining formula of `gelu`, for rewriting. -/
theorem gelu_def (x : ℝ) :
    gelu x =
      x * cdf (gaussianReal 0 1) x := rfl

/-- A scalar map with independently specified slopes on the two half-lines.  This is the normal form
of a positively homogeneous function on `ℝ`; the leaky ReLU with slope `a` on the negative side is
`piecewiseLinear 1 a`. -/
def piecewiseLinear (aPos aNeg x : ℝ) : ℝ :=
  if 0 ≤ x then aPos * x else aNeg * x

/-- The defining formula of `piecewiseLinear`, for rewriting. -/
theorem piecewiseLinear_def (aPos aNeg x : ℝ) :
    piecewiseLinear aPos aNeg x =
      if 0 ≤ x then aPos * x else aNeg * x := rfl

/-- ReLU has slope one on the positive half-line and slope zero on the negative one. -/
theorem relu_eq_piecewiseLinear : relu = piecewiseLinear 1 0 := by
  funext x
  rcases le_total 0 x with hx | hx
  · simp [piecewiseLinear_def, hx]
  · rcases hx.eq_or_lt with rfl | hx'
    · simp [piecewiseLinear_def]
    · simp [piecewiseLinear_def, hx, not_le.2 hx']

/-- The exponential Taylor expansion used in the chapter's function-approximation introduction. -/
theorem exp_eq_tsum_div_factorial (x : ℝ) :
    Real.exp x = ∑' k : ℕ, x ^ k / Nat.factorial k := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The perceptron with values `1` and `-1`, which the source mentions in a footnote, is the sign
function away from the convention-sensitive origin. -/
theorem ite_nonneg_one_neg_one_eq_sign {x : ℝ} (hx : x ≠ 0) :
    (if 0 ≤ x then 1 else -1) = Real.sign x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [ite_eq_right (not_le.2 hx), Real.sign_of_neg hx]
  · rw [ite_eq_left hx.le, Real.sign_of_pos hx]

lemma measurable_threshold : Measurable threshold := by
  simp only [funext threshold_def]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma threshold_nonneg (x : ℝ) : 0 ≤ threshold x := by
  simp only [threshold]
  split_ifs <;> norm_num

lemma threshold_le_one (x : ℝ) : threshold x ≤ 1 := by
  simp only [threshold]
  split_ifs <;> norm_num

@[simp] lemma threshold_of_nonneg {x : ℝ} (hx : 0 ≤ x) : threshold x = 1 := by
  simp [threshold, hx]

@[simp] lemma threshold_of_neg {x : ℝ} (hx : x < 0) : threshold x = 0 := by
  simp [threshold, not_le.mpr hx]

/-- The threshold activation takes only the values zero and one. -/
theorem threshold_eq_zero_or_one (x : ℝ) : threshold x = 0 ∨ threshold x = 1 := by
  rcases lt_or_ge x 0 with hx | hx
  · exact .inl (threshold_of_neg hx)
  · exact .inr (threshold_of_nonneg hx)

/-- The threshold activation is discontinuous at the origin.

Informal proof: `threshold 0 = 1`, whereas `threshold (-1 / (n+1)) = 0` and the latter inputs
converge to zero.  Continuity would force their outputs to converge to one, contradicting the
constant-zero limit.  See
<https://en.wikipedia.org/wiki/Heaviside_step_function#Analytic_approximations>. -/
theorem not_continuousAt_threshold_zero : ¬ ContinuousAt threshold 0 := by
  intro h
  rw [Metric.continuousAt_iff] at h
  obtain ⟨δ, hδ, hclose⟩ := h (1 / 2 : ℝ) (by norm_num)
  have hx : dist (-δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq]
    rw [sub_zero, show -δ / 2 = -(δ / 2) by ring, abs_neg,
      abs_of_nonneg (div_nonneg hδ.le (by norm_num))]
    linarith
  have hout := hclose hx
  have hxneg : -δ / 2 < 0 := by linarith
  rw [threshold_of_neg hxneg, threshold_of_nonneg (le_refl 0)] at hout
  norm_num [Real.dist_eq] at hout

lemma continuous_relu : Continuous relu := by
  simp only [funext relu_def]
  fun_prop

lemma measurable_relu : Measurable relu := continuous_relu.measurable

lemma continuous_piecewiseLinear (aPos aNeg : ℝ) : Continuous (piecewiseLinear aPos aNeg) := by
  simp only [funext (piecewiseLinear_def _ _)]
  refine continuous_if_le continuous_const continuous_id (by fun_prop) (by fun_prop) fun x hx => ?_
  simp [← hx]

lemma measurable_piecewiseLinear (aPos aNeg : ℝ) : Measurable (piecewiseLinear aPos aNeg) :=
  (continuous_piecewiseLinear aPos aNeg).measurable

lemma continuous_softplus : Continuous softplus := by
  simp only [funext softplus_def]
  exact Continuous.log (by fun_prop) (fun x => by positivity)

lemma measurable_softplus : Measurable softplus := continuous_softplus.measurable

lemma continuous_swish : Continuous swish := by
  simp only [funext swish_def]
  exact continuous_id.mul continuous_sigmoid

lemma measurable_swish : Measurable swish := continuous_swish.measurable

@[simp] theorem softplus_zero : softplus 0 = Real.log 2 := by
  simp only [softplus_def]
  congr 1
  norm_num

@[simp] theorem swish_zero : swish 0 = 0 := by
  simp [swish]

@[simp] theorem gelu_zero : gelu 0 = 0 := by
  simp [gelu]

-- Clearing the inverse in a `tanh`-style quotient: for `a ≠ 0`, the quotient
-- `(a - a⁻¹) / (a + a⁻¹)` equals the single-square form `(a * a - 1) / (a * a + 1)`.
-- This is the algebraic core of `tanh_eq_exp_two_mul`, independent of `exp`.
private lemma div_sub_inv_eq (a : ℝ) (ha : a ≠ 0) :
    (a - a⁻¹) / (a + a⁻¹) = (a * a - 1) / (a * a + 1) := by
  field_simp [ha]

-- Doubling the argument of the real exponential: `exp (2 * x) = exp x * exp x`.
-- This notation conversion is used in `tanh_eq_exp_two_mul` to turn the
-- double-angle exponential into a square of `exp x`.
private lemma exp_two_mul (x : ℝ) : Real.exp (2 * x) = Real.exp x * Real.exp x := by
  rw [two_mul, Real.exp_add]

/-- The second exact exponential formula for `tanh` displayed in Chapter 2.

Informal proof: start from Mathlib's `Real.tanh_eq`, multiply numerator and denominator by
`exp x`, and use `exp x * exp x = exp (2*x)` and `exp (-x) * exp x = 1`.  See
<https://en.wikipedia.org/wiki/Hyperbolic_functions#Exponential_definitions>. -/
theorem tanh_eq_exp_two_mul (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, exp_two_mul,
    div_sub_inv_eq (Real.exp x) (Real.exp_ne_zero x)]

/-- The Real.sigmoid/tanh identity in the source.

Informal proof: `sigmoid (2 y) = (1 + tanh y) / 2` (`Real.one_add_tanh_div_two`, the
two-state heat-bath probability) with `y = x / 2`. This is the standard identity recorded, for
example, at <https://en.wikipedia.org/wiki/Logistic_function#Mathematical_properties>. -/
theorem logistic_eq_half_add_half_tanh (x : ℝ) :
    Real.sigmoid x = 1 / 2 + 1 / 2 * Real.tanh (x / 2) := by
  have h := Real.one_add_tanh_div_two (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

/-- The CDF definition of GELU agrees with the error-function display in the source. -/
theorem gelu_eq_erf (x : ℝ) :
    gelu x = (1 / 2 + 1 / 2 * TauCeti.Real.erf (x / √2)) * x := by
  rw [gelu_def, TauCeti.Probability.cdf_gaussianReal_zero_one]
  ring

/-- Softplus is smooth. -/
theorem contDiff_softplus : ContDiff ℝ ⊤ softplus := by
  simp only [funext softplus_def]
  exact (contDiff_const.add (Real.contDiff_exp)).log (fun x => by positivity)

/-- SWISH is smooth. -/
theorem contDiff_swish : ContDiff ℝ ⊤ swish := by
  simp only [funext swish_def]
  exact contDiff_id.mul contDiff_sigmoid

/-- GELU is smooth. -/
theorem contDiff_gelu : ContDiff ℝ ⊤ gelu := by
  simp only [funext gelu_def]
  exact contDiff_id.mul (analyticOnNhd_cdf_gaussianReal 0 one_ne_zero).contDiff

theorem continuous_gelu : Continuous gelu := contDiff_gelu.continuous

lemma measurable_gelu : Measurable gelu := continuous_gelu.measurable

/-- The source's statement that `tanh x ≈ x` near zero, made exact by its derivative. -/
theorem hasDerivAt_tanh_zero : HasDerivAt Real.tanh 1 0 := by
  simpa using Real.hasDerivAt_tanh 0

/-- Softplus agrees with the identity to within a vanishing error at `+∞`.

Informal proof: `log (1 + exp x) - x = log (1 + exp (-x)) → log 1 = 0`.  See
<https://en.wikipedia.org/wiki/Softplus>. -/
theorem tendsto_softplus_sub_id_atTop : Tendsto (fun x => softplus x - x) atTop (nhds 0) := by
  have h : (fun x => softplus x - x) = fun x => Real.log (1 + Real.exp (-x)) := by
    funext x
    simp only [softplus_def]
    calc
      Real.log (1 + Real.exp x) - x = Real.log (1 + Real.exp x) - Real.log (Real.exp x) := by
        rw [Real.log_exp x]
      _ = Real.log ((1 + Real.exp x) / Real.exp x) := by
        rw [← Real.log_div (by positivity : (1 + Real.exp x) ≠ 0) (Real.exp_ne_zero x)]
      _ = Real.log (1 + Real.exp (-x)) := by
        congr 1
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero x]
        ring
  rw [h]
  have hz : Tendsto (fun x => 1 + Real.exp (-x)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds (1 : ℝ))).add
      Real.tendsto_exp_neg_atTop_nhds_zero
  have hc : ContinuousAt Real.log (1 : ℝ) := Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)
  simpa [Function.comp_def, Real.log_one] using hc.tendsto.comp hz

/-- Softplus matches the dominant exponential at `-∞`.

Informal proof: `log (1 + exp x) / exp x → 1` using `log (1 + y) / y → 1` as `y → 0`. See
<https://en.wikipedia.org/wiki/Softplus>. -/
theorem tendsto_softplus_div_exp_atBot :
    Tendsto (fun x => softplus x / Real.exp x) atBot (nhds 1) := by
  have hslope : Tendsto (fun y : ℝ => Real.log (1 + y) / y)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
    have hd : HasDerivAt Real.log (1 : ℝ) 1 := by
      simpa using Real.hasDerivAt_log (x := 1) one_ne_zero
    have hzero := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
    refine hzero.congr' ?_
    filter_upwards with y
    dsimp
    simp [Real.log_one]
    ring
  have hg : Tendsto (fun x => Real.exp x) atBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    Real.tendsto_exp_atBot_nhdsGT
  have hlim : Tendsto (fun x => Real.log (1 + Real.exp x) / Real.exp x) atBot (nhds 1) :=
    hslope.comp hg
  have h : (fun x => softplus x / Real.exp x) = fun x =>
      Real.log (1 + Real.exp x) / Real.exp x := by
    funext x
    simp only [softplus_def]
  simpa [h] using hlim

/-- SWISH agrees with the identity to within a vanishing error at `+∞`.

Informal proof: multiply the `+∞` Real.sigmoid limit against `x`, using that the correction term
`x * Real.sigmoid (-x)` is dominated by the exponential decay of `Real.sigmoid (-x)`. -/
theorem tendsto_swish_sub_id_atTop : Tendsto (fun x => swish x - x) atTop (nhds 0) := by
  have h1 : Tendsto (fun x => x * Real.exp (-x)) atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  have h2 : Tendsto (fun x => (Real.exp (-x) + 1)⁻¹) atTop (nhds 1) := by
    have h : Tendsto (fun x => Real.exp (-x) + 1) atTop (nhds 1) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.add
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds (1 : ℝ)))
    simpa using h.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h : Tendsto (fun x => (x * Real.exp (-x)) * (Real.exp (-x) + 1)⁻¹) atTop (nhds 0) := by
    simpa using h1.mul h2
  have hswish : (fun x => swish x - x) = fun x =>
      -((x * Real.exp (-x)) * (Real.exp (-x) + 1)⁻¹) := by
    funext x
    simp only [swish_def, Real.sigmoid_def]
    field_simp
    ring
  rw [hswish]
  simpa using h.neg

/-- SWISH vanishes at `-∞`.

Informal proof: `swish x = x * Real.sigmoid x` with `Real.sigmoid x` decaying like `exp x`, so the
product of the linearly growing `|x|` against the exponentially decaying `Real.sigmoid x`
vanishes. -/
theorem tendsto_swish_atBot : Tendsto swish atBot (nhds 0) := by
  have hxexp : Tendsto (fun x => x * Real.exp x) atBot (nhds 0) := by
    have h : Tendsto (fun y : ℝ => -(y * Real.exp (-y))) atTop (nhds 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
    simpa [Function.comp_def, neg_mul, neg_neg] using h.comp tendsto_neg_atBot_atTop
  have hd : Tendsto (fun x => 1 + Real.exp x) atBot (nhds 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (nhds (1 : ℝ))).add
      Real.tendsto_exp_atBot
  have hinv : Tendsto (fun x => (1 + Real.exp x)⁻¹) atBot (nhds 1) := by
    simpa using hd.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h : Tendsto (fun x => (x * Real.exp x) * (1 + Real.exp x)⁻¹) atBot (nhds 0) := by
    simpa using hxexp.mul hinv
  have hswish : (fun x => swish x) = fun x => (x * Real.exp x) * (1 + Real.exp x)⁻¹ := by
    funext x
    simp only [swish_def, Real.sigmoid_def]
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero x]
    ring
  simpa [hswish] using h

/-- GELU agrees with the identity to within a vanishing error at `+∞`.

Informal proof: `gelu x - x = -x (1 - Φ(x))`, and `x (1 - Φ(x)) → 0` by the bound of the Gaussian
tail by the density divided by `x`. -/
theorem tendsto_gelu_sub_id_atTop : Tendsto (fun x => gelu x - x) atTop (nhds 0) := by
  refine (neg_zero (G := ℝ) ▸ tendsto_mul_one_sub_cdf_gaussianReal_atTop.neg).congr fun x => ?_
  rw [gelu_def]
  ring

/-- GELU vanishes at `-∞`.

Informal proof: by the CDF symmetry `Φ(-x) = 1 - Φ(x)`, `gelu (-x) = -x (1 - Φ(x))`, and
`x (1 - Φ(x)) → 0` as `x → ∞`. -/
theorem tendsto_gelu_atBot : Tendsto gelu atBot (nhds 0) := by
  refine (neg_zero (G := ℝ) ▸
    (tendsto_mul_one_sub_cdf_gaussianReal_atTop.comp tendsto_neg_atBot_atTop).neg).congr fun x => ?_
  rw [Function.comp_apply, gelu_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Positive one-homogeneity of a scalar activation. -/
def PosHomogeneous (σ : ℝ → ℝ) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, σ (c * x) = c * σ x

lemma PosHomogeneous.zero {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) : σ 0 = 0 := by
  have h := hσ (by norm_num : (0 : ℝ) < 2) 0
  norm_num at h ⊢
  linarith

/-- The historical perceptron activation is not positively homogeneous. -/
theorem not_posHomogeneous_threshold : ¬ PosHomogeneous threshold := by
  intro h
  have h0 := h.zero
  simp [threshold] at h0

/-- Logistic is not positively homogeneous; in particular, it does not pass through the origin. -/
theorem not_posHomogeneous_logistic : ¬ PosHomogeneous Real.sigmoid := by
  intro h
  have h0 := h.zero
  rw [Real.sigmoid_zero] at h0
  norm_num at h0

/-- The linear activation `x ↦ a * x` is positively homogeneous. -/
lemma posHomogeneous_linear (a : ℝ) : PosHomogeneous fun x => a * x :=
  fun c _ x => mul_left_comm a c x

/-- The identity activation is positively homogeneous. -/
lemma posHomogeneous_id : PosHomogeneous id :=
  fun _ _ _ => rfl

lemma posHomogeneous_relu : PosHomogeneous relu := by
  intro c hc x
  simp only [relu]
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hc.le hx)]
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    rw [max_eq_right hx', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hx')]
    ring

/-- The hyperbolic tangent is not positively homogeneous: otherwise `tanh (1 / tanh 1)` would be
one, but `tanh` is smaller than one. -/
theorem not_posHomogeneous_tanh : ¬ PosHomogeneous Real.tanh := by
  intro h
  have h1 : 0 < Real.tanh 1 := Real.tanh_pos_iff.2 one_pos
  have h2 := h (inv_pos.2 h1) 1
  rw [inv_mul_cancel₀ h1.ne'] at h2
  exact (Real.tanh_lt_one _).ne h2

/-- Softplus is not positively homogeneous, because it is not zero at the origin. -/
theorem not_posHomogeneous_softplus : ¬ PosHomogeneous softplus := fun h =>
  (Real.log_pos one_lt_two).ne' (softplus_zero ▸ h.zero)

/-- SWISH is not positively homogeneous, because the logistic function takes different values at `1`
and `2`. -/
theorem not_posHomogeneous_swish : ¬ PosHomogeneous swish := by
  intro h
  have h2 := h two_pos 1
  simp only [swish_def, mul_one, one_mul] at h2
  exact absurd (Real.sigmoid_strictMono.injective (mul_left_cancel₀ two_ne_zero h2)) (by norm_num)

/-- GELU is not positively homogeneous, because the standard normal distribution function takes
different values at `1` and `2`. -/
theorem not_posHomogeneous_gelu : ¬ PosHomogeneous gelu := by
  intro h
  have h2 := h two_pos 1
  simp only [gelu_def, mul_one, one_mul] at h2
  exact absurd ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective
    (mul_left_cancel₀ two_ne_zero h2)) (by norm_num)

/-- The activations described by the source as introducing an intrinsic scale are not positively
one-homogeneous.  See the discussion of homogeneous functions at
<https://en.wikipedia.org/wiki/Homogeneous_function#Positive_homogeneity>. -/
theorem nonhomogeneous_activations :
    ¬ PosHomogeneous Real.tanh ∧ ¬ PosHomogeneous softplus ∧
      ¬ PosHomogeneous swish ∧ ¬ PosHomogeneous gelu :=
  ⟨not_posHomogeneous_tanh, not_posHomogeneous_softplus, not_posHomogeneous_swish,
    not_posHomogeneous_gelu⟩

/-- The sine activation is not positively one-homogeneous.

This named result avoids making downstream users recover the fact indirectly from the
piecewise-linear classification. -/
theorem not_posHomogeneous_sin : ¬ PosHomogeneous Real.sin := by
  intro h
  have htwo := h (by norm_num : (0 : ℝ) < 2) (Real.pi / 2)
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi,
    Real.sin_pi_div_two] at htwo
  norm_num at htwo

/-- A positively homogeneous scalar activation has a genuine kink at zero exactly when its two
half-line slopes differ.

Informal proof: the right derivative of `piecewiseLinear aPos aNeg` at zero is `aPos` and the left
derivative is `aNeg`; differentiability forces equality.  If they agree, the function is globally
linear.  See <https://en.wikipedia.org/wiki/Piecewise_linear_function>. -/
theorem differentiableAt_piecewiseLinear_zero_iff (aPos aNeg : ℝ) :
    DifferentiableAt ℝ (piecewiseLinear aPos aNeg) 0 ↔ aPos = aNeg := by
  constructor
  · intro hd
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    have hright : Tendsto (fun y : ℝ => aPos) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (deriv (piecewiseLinear aPos aNeg) 0)) := by
      have h := hslope.mono_left (nhdsGT_le_nhdsNE 0)
      refine h.congr' ?_
      change ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        slope (piecewiseLinear aPos aNeg) 0 y = aPos
      rw [eventually_nhdsWithin_iff]
      filter_upwards with y hy
      dsimp [slope, piecewiseLinear]
      simp [le_of_lt (Set.mem_Ioi.mp hy)]
      have hy0 : y ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hy)
      field_simp [hy0]
    have hleft : Tendsto (fun y : ℝ => aNeg) (nhdsWithin (0 : ℝ) (Set.Iio 0))
        (nhds (deriv (piecewiseLinear aPos aNeg) 0)) := by
      have h := hslope.mono_left (nhdsLT_le_nhdsNE 0)
      refine h.congr' ?_
      change ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Iio 0),
        slope (piecewiseLinear aPos aNeg) 0 y = aNeg
      rw [eventually_nhdsWithin_iff]
      filter_upwards with y hy
      dsimp [slope, piecewiseLinear]
      simp [not_le.mpr (Set.mem_Iio.mp hy)]
      have hy0 : y ≠ 0 := ne_of_lt (Set.mem_Iio.mp hy)
      field_simp [hy0]
    have haPos : aPos = deriv (piecewiseLinear aPos aNeg) 0 := tendsto_const_nhds_iff.mp hright
    have haNeg : aNeg = deriv (piecewiseLinear aPos aNeg) 0 := tendsto_const_nhds_iff.mp hleft
    exact haPos.trans haNeg.symm
  · intro h
    have hf : piecewiseLinear aPos aNeg = fun x : ℝ => aPos * x := by
      funext x
      rw [h]
      by_cases hx : 0 ≤ x
      · simp [piecewiseLinear, hx]
      · simp [piecewiseLinear, hx]
    rw [hf]
    exact (hasDerivAt_const_mul aPos).differentiableAt

/-- ReLU has a genuine kink at the origin. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ relu 0 := by
  simp [relu_eq_piecewiseLinear, differentiableAt_piecewiseLinear_zero_iff]

lemma posHomogeneous_piecewiseLinear (aPos aNeg : ℝ) :
    PosHomogeneous (piecewiseLinear aPos aNeg) := by
  intro c hc x
  by_cases hx : 0 ≤ x
  · have hcx : 0 ≤ c * x := mul_nonneg hc.le hx
    simp [piecewiseLinear, hx, hcx]
    ring
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hcx : ¬ 0 ≤ c * x := not_le.mpr (mul_neg_of_pos_of_neg hc hxneg)
    simp [piecewiseLinear, hx, hcx]
    ring

/-- Every positively one-homogeneous scalar function is linear on each of the
two half-lines, with slopes `σ 1` and `-σ (-1)`. -/
theorem PosHomogeneous.eq_piecewiseLinear {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) :
    σ = piecewiseLinear (σ 1) (-σ (-1)) := by
  funext x
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · simp [hx0, piecewiseLinear, hσ.zero]
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have h := hσ hxpos 1
      rw [piecewiseLinear, ite_eq_left hx]
      simpa only [mul_one] using h.trans (mul_comm x (σ 1))
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hpos : 0 < -x := neg_pos.mpr hxneg
    have h := hσ hpos (-1)
    have harg : (-x) * (-1 : ℝ) = x := by ring
    rw [harg] at h
    rw [piecewiseLinear, ite_eq_right hx]
    calc
      σ x = (-x) * σ (-1) := h
      _ = (-σ (-1)) * x := by ring

/-- A positively homogeneous activation is homogeneous for nonnegative factors too. -/
lemma PosHomogeneous.map_mul_of_nonneg {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) {c : ℝ} (hc : 0 ≤ c)
    (t : ℝ) : σ (c * t) = c * σ t := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [hσ.zero]
  · exact hσ hc t

/-- A positively homogeneous activation grows at most linearly. -/
lemma PosHomogeneous.abs_le {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (t : ℝ) :
    |σ t| ≤ (|σ 1| + |σ (-1)|) * |t| := by
  rcases le_total 0 t with ht | ht
  · have h := hσ.map_mul_of_nonneg ht 1
    rw [mul_one] at h
    rw [h, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  · have h := hσ.map_mul_of_nonneg (neg_nonneg.2 ht) (-1)
    rw [neg_mul_neg, mul_one] at h
    rw [h, abs_mul, abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)

/-- A positively homogeneous activation is measurable. -/
@[fun_prop]
lemma PosHomogeneous.measurable {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) : Measurable σ := by
  rw [hσ.eq_piecewiseLinear]
  unfold piecewiseLinear
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

/-- Classification of positive one-homogeneous scalar activations. -/
theorem posHomogeneous_iff_eq_piecewiseLinear {σ : ℝ → ℝ} :
    PosHomogeneous σ ↔ σ = piecewiseLinear (σ 1) (-σ (-1)) := by
  constructor
  · exact PosHomogeneous.eq_piecewiseLinear
  · intro h
    rw [h]
    exact posHomogeneous_piecewiseLinear _ _

/-- The positively homogeneous activations with `σ 1 = 1` are the leaky ReLUs: the slope on the
negative side is the only free parameter once the positive side is normalized to slope one. -/
theorem posHomogeneous_and_apply_one_iff_exists_piecewiseLinear_one {σ : ℝ → ℝ} :
    (PosHomogeneous σ ∧ σ 1 = 1) ↔ ∃ a : ℝ, σ = piecewiseLinear 1 a := by
  constructor
  · rintro ⟨hσ, h1⟩
    exact ⟨-σ (-1), by simpa only [h1] using hσ.eq_piecewiseLinear⟩
  · rintro ⟨a, rfl⟩
    exact ⟨posHomogeneous_piecewiseLinear 1 a, by simp [piecewiseLinear_def]⟩

end NeuralNetwork

end

end
