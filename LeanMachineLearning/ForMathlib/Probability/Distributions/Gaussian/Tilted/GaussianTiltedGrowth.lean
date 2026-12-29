/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.SymmetricTilt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedAbsMonotone
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedCramerRao
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedEntropy
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Growth in the starting point of a tilted Gaussian step

Let `y` be a standard Gaussian variable, and let `W` be an even convex function with a derivative
bounded by `L`. The step from `x` to `x + s y` with the additional density proportional to
`exp (W (x + s y))` pushes the end point away from `0`. So the mean of a function that increases
with the absolute value of the end point increases with `|x|`
(`ProbabilityTheory.integral_tilted_comp_add_mul_gaussianReal_le_of_abs_le`). This file gives a
lower bound of the increase for the function `z ↦ -exp (-b z ^ 2)`: it is at least a constant times
`exp (-b (1 + s²) x²) - exp (-b (1 + s²) x'²)`, which has the same form with a larger number `b`. So
the bound can be iterated over many steps.

The proof differentiates in the starting point. Integration by parts brings the derivative to a form
in which the terms with `W` have a sign, by the positive correlation of a function of `|z|` and an
odd monotone function in a positive field. The remaining mean of `exp (-b z²)` is bounded below by
Jensen's inequality and a bound of the second moment.

## Main results

* `ProbabilityTheory.integral_mul_integral_le_integral_mul_comp_tilted_gaussianReal`: the positive
  correlation at the end point of the step.
* `ProbabilityTheory.integral_sq_comp_add_mul_tilted_gaussianReal_le`: the second moment of the end
  point.
* `ProbabilityTheory.exp_neg_mul_sq_le_integral_tilted_gaussianReal`: a lower bound of the mean of
  `exp (-b z²)`.
* `ProbabilityTheory.mul_exp_sub_exp_le_integral_tilted_gaussianReal_sub`: the lower bound of the
  increase.
* `ProbabilityTheory.mul_exp_neg_mul_sq_le_integral_tilted_gaussianReal`,
  `ProbabilityTheory.mul_exp_sub_exp_le_integral_tilted_gaussianReal_sub_of_growth`: a Gaussian
  lower bound and a Gaussian lower bound of an increase pass through a step.
-/

public section

open MeasureTheory Set Asymptotics Filter

namespace ProbabilityTheory

variable {W F ψ : ℝ → ℝ} {L D b s x x' C : ℝ}

/-! ### Correlation at the end point of a step -/

/-- Let `x ≥ 0`, let `W` be even, and let `ψ` be bounded, odd and nonnegative on `[0, ∞)`. Then the
mean of `ψ` at the end point of the step from `x` with the tilt `W` is nonnegative. -/
theorem integral_comp_add_mul_tilted_gaussianReal_nonneg_of_odd (hψm : Measurable ψ)
    (hψ : ψ.Odd) (hψ0 : ∀ y, 0 ≤ y → 0 ≤ ψ y) (hC : ∀ y, |ψ y| ≤ C) (hW : W.Even)
    (hi : ∀ a, Integrable (fun y => Real.exp (W (s * y) + a * y)) (gaussianReal 0 1))
    (hx : 0 ≤ x) :
    0 ≤ ∫ y, ψ (x + s * y) ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa only [zero_mul, add_zero] using integral_nonneg fun _ => hψ0 x hx
  rw [integral_tilted_comp_add_mul_gaussianReal ψ W hs,
    integral_tilted_add_mul_of_odd (φ := fun y => ψ (s * y)) (g := fun y => W (s * y))
      (fun y => by rw [mul_neg, hψ]) (fun y => by rw [mul_neg, hW]) (hi _)
    ((hi _).bdd_mul (c := C) (hψm.comp (measurable_const_mul s)).aestronglyMeasurable
      (ae_of_all _ fun y => hC _))]
  refine integral_nonneg fun y => ?_
  have e : x / s * y = x / s ^ 2 * (s * y) := by field_simp
  have hc : 0 ≤ x / s ^ 2 := by positivity
  rcases le_total 0 (s * y) with h | h
  · exact mul_nonneg (hψ0 _ h) (Real.tanh_nonneg_iff.2 (e ▸ mul_nonneg hc h))
  · refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
    · have := hψ0 _ (neg_nonneg.2 h)
      rwa [hψ, neg_nonneg] at this
    · rw [← neg_nonneg, ← Real.tanh_neg, e, ← mul_neg]
      refine Real.tanh_nonneg_iff.2 ?_
      exact mul_nonneg hc (neg_nonneg.2 h)

/-- **Positive correlation at the end point of a step.** Let `x ≥ 0`, let `W` be even, let `φ` be
bounded and nondecreasing in `|z|`, and let `ψ` be bounded, odd and nondecreasing. For the end point
`z = x + s y` of the step with the tilt `W`, the product of the means of `φ z` and `ψ z` is at most
the mean of `φ z ψ z`. -/
theorem integral_mul_integral_le_integral_mul_comp_tilted_gaussianReal {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφ : ∀ z w, |z| ≤ |w| → φ z ≤ φ w) (hφC : ∀ y, |φ y| ≤ C)
    (hψ : ψ.Odd) (hψm : Monotone ψ) (hL : ∀ y, |ψ y| ≤ L) (hW : W.Even)
    (hi : ∀ a, Integrable (fun y => Real.exp (W (s * y) + a * y)) (gaussianReal 0 1))
    (hx : 0 ≤ x) :
    (∫ y, φ (x + s * y) ∂(gaussianReal 0 1).tilted fun y => W (x + s * y)) *
        ∫ y, ψ (x + s * y) ∂(gaussianReal 0 1).tilted (fun y => W (x + s * y)) ≤
      ∫ y, φ (x + s * y) * ψ (x + s * y) ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) := by
  wlog hs : 0 ≤ s generalizing s
  · have h := this (s := -s) (fun a => by
      simpa only [neg_mul, hW.eq] using hi a) (by linarith)
    have e (F : ℝ → ℝ) : ∫ y, F (x + -s * y) ∂(gaussianReal 0 1).tilted
        (fun y => W (x + -s * y)) =
          ∫ y, F (x + s * y) ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) := by
      simp only [integral_tilted_eq_div]
      rw [← integral_neg_eq_self (fun y => F (x + -s * y) * Real.exp (W (x + -s * y))),
        ← integral_neg_eq_self (fun y => Real.exp (W (x + -s * y)))]
      simp only [neg_mul_neg]
    rwa [e φ, e ψ, e fun y => φ y * ψ y] at h
  rcases hs.eq_or_lt with rfl | hs
  · have h1 : IsProbabilityMeasure ((gaussianReal 0 1).tilted fun _ => W x) := by
      rw [tilted_const]; infer_instance
    simp
  have hφs := hφm.comp (measurable_const_mul s)
  have hψs := hψm.measurable.comp (measurable_const_mul s)
  have hmul : ∀ y, ‖φ (s * y) * ψ (s * y)‖ ≤ C * L := fun y => by
    rw [norm_mul]
    exact mul_le_mul (hφC _) (hL _) (norm_nonneg _) ((abs_nonneg _).trans (hφC 0))
  rw [integral_tilted_comp_add_mul_gaussianReal φ W hs.ne',
    integral_tilted_comp_add_mul_gaussianReal ψ W hs.ne',
    integral_tilted_comp_add_mul_gaussianReal (fun y => φ y * ψ y) W hs.ne']
  exact integral_mul_integral_le_integral_mul_tilted_add_mul
    (φ := fun y => φ (s * y)) (ψ := fun y => ψ (s * y))
    (fun z w h => hφ _ _ (by rw [abs_mul, abs_mul]; gcongr))
    (fun y => by rw [mul_neg, hψ]) (hψm.comp fun _ _ h => mul_le_mul_of_nonneg_left h hs.le)
    (fun y => by rw [mul_neg, hW]) (div_nonneg hx hs.le) (hi _)
    ((hi _).bdd_mul hφs.aestronglyMeasurable (ae_of_all _ fun y => hφC _))
    ((hi _).bdd_mul hψs.aestronglyMeasurable (ae_of_all _ fun y => hL _))
    ((hi _).bdd_mul (hφs.mul hψs).aestronglyMeasurable (ae_of_all _ hmul))

/-! ### Moments -/

/-- **The first two moments of a tilted Gaussian measure.** If the exponent `F` has a derivative
bounded by `D`, then the mean has absolute value at most `D`, and the second moment is at most
`2 + D ^ 2`. -/
theorem integral_sq_tilted_gaussianReal_le (hF : Differentiable ℝ F) (hD : ∀ y, |deriv F y| ≤ D) :
    |∫ y, y ∂(gaussianReal 0 1).tilted F| ≤ D ∧
      ∫ y, y ^ 2 ∂(gaussianReal 0 1).tilted F ≤ 2 + D ^ 2 := by
  have := isProbabilityMeasure_tilted (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)
  have h2 : MemLp (fun y : ℝ => y) 2 ((gaussianReal 0 1).tilted F) :=
    memLp_two_tilted_gaussianReal_of_isBigO hF hD measurable_id
      (LipschitzWith.isBigO_one_add_abs .id)
  have hd2 : MemLp (deriv F) 2 ((gaussianReal 0 1).tilted F) :=
    .of_bound (measurable_deriv F).aestronglyMeasurable D
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hD y))
  have i2 := h2.integrable_sq
  have i3 := hd2.integrable_mul h2
  constructor
  · rw [integral_id_tilted_gaussianReal hF hD, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := (gaussianReal 0 1).tilted F)
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hD y))
  have hibp := integral_sub_deriv_mul_tilted_gaussianReal hF hD differentiable_id
    (C := 1) (fun y => by simp)
  have e1 : (fun y => (y - deriv F y) * id y) = fun y => y ^ 2 - deriv F y * y :=
    funext fun y => by rw [id]; ring
  have e2 := integral_sub i2 i3
  simp only [Pi.mul_apply] at e2
  rw [e1, e2] at hibp
  simp only [deriv_id, integral_const, probReal_univ, smul_eq_mul, mul_one] at hibp
  have h3 := integral_mono i3 (((integrable_const (D ^ 2)).add i2).div_const 2) fun y => by
    simp only [Pi.mul_apply, Pi.add_apply]
    linarith [sq_le_sq' (abs_le.1 (hD y)).1 (abs_le.1 (hD y)).2, sq_nonneg (deriv F y - y),
      sub_sq (deriv F y) y]
  simp only [Pi.mul_apply, Pi.add_apply] at h3
  rw [integral_div, integral_add (integrable_const _) i2] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

section Step

variable (hW : Differentiable ℝ W) (hL : ∀ y, |deriv W y| ≤ L)

include hW hL

/-- **The second moment of the end point of a step** from `x`, for a tilt `W` with a derivative
bounded by `L`. -/
theorem integral_sq_comp_add_mul_tilted_gaussianReal_le (x s : ℝ) :
    Integrable (fun y => (x + s * y) ^ 2) ((gaussianReal 0 1).tilted fun y => W (x + s * y)) ∧
    ∫ y, (x + s * y) ^ 2 ∂(gaussianReal 0 1).tilted (fun y => W (x + s * y)) ≤
      (1 + s ^ 2) * (x ^ 2 + L ^ 2 * s ^ 2) + 2 * s ^ 2 := by
  have hF : Differentiable ℝ fun y => W (x + s * y) := by fun_prop
  have hD (y : ℝ) : |deriv (fun y => W (x + s * y)) y| ≤ |s| * L := by
    have h : HasDerivAt (fun y => W (x + s * y)) (s * deriv W (x + s * y)) y :=
      ((hW _).hasDerivAt.comp y ((hasDerivAt_id' y).const_mul s |>.const_add x)).congr_deriv
        (by ring)
    rw [h.deriv, abs_mul]
    exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg s)
  have := isProbabilityMeasure_tilted (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)
  obtain ⟨hmb, hsq⟩ := integral_sq_tilted_gaussianReal_le hF hD
  have h2 : MemLp (fun y : ℝ => y) 2 ((gaussianReal 0 1).tilted fun y => W (x + s * y)) :=
    memLp_two_tilted_gaussianReal_of_isBigO hF hD measurable_id
      (LipschitzWith.isBigO_one_add_abs .id)
  set ν := (gaussianReal 0 1).tilted fun y => W (x + s * y)
  have i1 := h2.integrable one_le_two
  have e3 : (fun y : ℝ => (x + s * y) ^ 2) = fun y => x ^ 2 + 2 * x * s * y + s ^ 2 * y ^ 2 :=
    funext fun y => by ring
  have i4 := (integrable_const (μ := ν) (x ^ 2)).add (i1.const_mul (2 * x * s))
  have i5 := h2.integrable_sq.const_mul (s ^ 2)
  rw [e3]
  refine ⟨i4.add i5, ?_⟩
  have e4 := integral_add i4 i5
  simp only [Pi.add_apply] at e4
  rw [e4, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul,
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have h4 : 2 * x * s * ∫ y, y ∂ν ≤ s ^ 2 * x ^ 2 + (|s| * L) ^ 2 := by
    linarith [sq_le_sq' (abs_le.1 hmb).1 (abs_le.1 hmb).2, sq_nonneg (s * x - ∫ y, y ∂ν),
      sub_sq (s * x) (∫ y, y ∂ν), mul_pow s x 2]
  have h5 := mul_le_mul_of_nonneg_left hsq (sq_nonneg s)
  rw [mul_pow, sq_abs] at h4 h5
  linarith

/-- **A lower bound of the mean of `exp (-b z²)`** at the end point `z = x + s y` of a step, by
Jensen's inequality and the bound of the second moment. -/
theorem exp_neg_mul_sq_le_integral_tilted_gaussianReal (hb : 0 ≤ b) (x s : ℝ) :
    Real.exp (-(b * ((1 + s ^ 2) * (x ^ 2 + L ^ 2 * s ^ 2) + 2 * s ^ 2))) ≤
      ∫ y, Real.exp (-(b * (x + s * y) ^ 2))
        ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) := by
  have hi : Integrable (fun y => Real.exp (W (x + s * y))) (gaussianReal 0 1) := by
    simpa only [zero_mul, one_mul] using integrable_exp_mul_comp_gaussianReal_of_isBigO
      hW.continuous.measurable (hW.lipschitzWith_of_abs_deriv_le hL).isBigO_one_add_abs 1 x s
  have := isProbabilityMeasure_tilted hi
  obtain ⟨hsq, hsq'⟩ := integral_sq_comp_add_mul_tilted_gaussianReal_le hW hL x s
  refine le_trans (Real.exp_le_exp.2 ?_) (convexOn_exp.map_integral_le
    (f := fun y => -(b * (x + s * y) ^ 2)) Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (hsq.const_mul b).neg
    (.of_bound (Measurable.aestronglyMeasurable (by dsimp only [Function.comp_def]; fun_prop)) 1
      (ae_of_all _ fun y => ?_)))
  · rw [integral_neg, integral_const_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hsq' hb)
  · rw [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

end Step

/-! ### The increase of the mean of a Gaussian function -/

private theorem hasDerivAt_exp_neg_mul_sq (b y : ℝ) :
    HasDerivAt (fun y => Real.exp (-(b * y ^ 2))) (-(2 * b) * (y * Real.exp (-(b * y ^ 2)))) y :=
  ((((hasDerivAt_pow 2 y).const_mul b).fun_neg).exp).congr_deriv (by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)

private theorem abs_exp_neg_mul_sq_le_one (hb : 0 ≤ b) (y : ℝ) :
    |Real.exp (-(b * y ^ 2))| ≤ 1 := by
  rw [Real.abs_exp]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

private theorem abs_deriv_exp_neg_mul_sq_le (hb : 0 ≤ b) (y : ℝ) :
    |deriv (fun y => Real.exp (-(b * y ^ 2))) y| ≤ 2 * (1 + b) := by
  have h2 : (b * y ^ 2) * Real.exp (-(b * y ^ 2)) ≤ 1 := by
    calc (b * y ^ 2) * Real.exp (-(b * y ^ 2))
        ≤ Real.exp (b * y ^ 2) * Real.exp (-(b * y ^ 2)) := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (b * y ^ 2)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := (Real.exp_pos (-(b * y ^ 2))).le
  have h4 := (abs_le.1 (abs_exp_neg_mul_sq_le_one hb y)).2
  rw [(hasDerivAt_exp_neg_mul_sq b y).deriv]
  simp only [abs_mul, abs_neg, abs_of_nonneg hb, abs_of_nonneg h3, abs_two]
  have h5 := mul_nonneg (mul_nonneg hb h3) (sq_nonneg (|y| - 1))
  rw [sub_sq, sq_abs] at h5
  linarith [mul_le_mul_of_nonneg_left h4 hb]

private theorem integrable_exp_comp_mul_add_mul (hW : Differentiable ℝ W)
    (hL : ∀ y, |deriv W y| ≤ L) (s a : ℝ) :
    Integrable (fun y => Real.exp (W (s * y) + a * y)) (gaussianReal 0 1) := by
  have hd (y : ℝ) : HasDerivAt (fun y => W (s * y) + a * y) (s * deriv W (s * y) + a) y :=
    (((hW (s * y)).hasDerivAt.comp y ((hasDerivAt_id' y).const_mul s)).add
      ((hasDerivAt_id' y).const_mul a)).congr_deriv (by ring)
  refine integrable_exp_gaussianReal_of_abs_deriv_le (D := |s| * L + |a|)
    (fun y => (hd y).differentiableAt) fun y => ?_
  rw [(hd y).deriv]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg s)

/-- Integration by parts for the mean of `z exp (-b z²)` at the end point of a step, and a lower
bound: the term with `W'` is nonnegative for `x ≥ 0`. -/
private theorem mul_integral_exp_neg_mul_sq_le (hW : Differentiable ℝ W)
    (hL : ∀ y, |deriv W y| ≤ L) (hWe : W.Even) (hc : ConvexOn ℝ univ W) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (s : ℝ) :
    x * ∫ y, Real.exp (-(b * (x + s * y) ^ 2)) ∂(gaussianReal 0 1).tilted
        (fun y => W (x + s * y)) ≤
      (1 + 2 * b * s ^ 2) * ∫ y, (x + s * y) * Real.exp (-(b * (x + s * y) ^ 2))
        ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) := by
  set w : ℝ → ℝ := fun y => Real.exp (-(b * y ^ 2)) with hw
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hw1 : ∀ y, |w y| ≤ 1 := abs_exp_neg_mul_sq_le_one hb
  have hw'b : ∀ y, |deriv w y| ≤ 2 * (1 + b) := abs_deriv_exp_neg_mul_sq_le hb
  have hwdiff : Differentiable ℝ w := fun y => (hasDerivAt_exp_neg_mul_sq b y).differentiableAt
  have hwm := hwdiff.continuous.measurable
  have hWo : (deriv W).Odd := hWe.deriv
  have hWm : Monotone (deriv W) := monotoneOn_univ.1 (hc.monotoneOn_deriv fun y _ => hW y)
  have hPb (y : ℝ) : |deriv W y * w y| ≤ L := by
    rw [abs_mul]
    exact (mul_le_mul (hL y) (hw1 y) (abs_nonneg _) hL0).trans_eq (mul_one L)
  have hi : Integrable (fun y => Real.exp (W (x + s * y))) (gaussianReal 0 1) := by
    simpa only [zero_mul, one_mul] using integrable_exp_mul_comp_gaussianReal_of_isBigO
      hW.continuous.measurable (hW.lipschitzWith_of_abs_deriv_le hL).isBigO_one_add_abs 1 x s
  have hprob := isProbabilityMeasure_tilted hi
  have hodd := integral_comp_add_mul_tilted_gaussianReal_nonneg_of_odd (s := s)
    (ψ := fun y => deriv W y * w y) ((measurable_deriv W).mul hwm)
    (fun y => by simp only [hWo y, hw, neg_sq, neg_mul])
    (fun y hy => mul_nonneg (by simpa using (hWo.map_zero ▸ hWm hy :)) (Real.exp_pos _).le)
    hPb hWe (integrable_exp_comp_mul_add_mul hW hL s) hx
  have hibp := integral_id_mul_comp_tilted_gaussianReal hW hL hwdiff hw1 hw'b 1 x s
  have h1 := integrable_id_mul_tilted_gaussianReal (hW.lipschitzWith_of_abs_deriv_le hL)
    (B := fun y => w (x + s * y)) (by fun_prop) (fun y => hw1 _) 1 x s
  simp only [one_mul] at hibp h1
  set ν := (gaussianReal 0 1).tilted fun y => W (x + s * y) with hν
  have hint {F : ℝ → ℝ} {c : ℝ} (hF : Measurable F) (hc : ∀ y, |F y| ≤ c) :
      Integrable (fun y => F (x + s * y)) ν :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) c (ae_of_all _ fun _ => hc _)
  have hA : ∫ y, (x + s * y) * w (x + s * y) ∂ν =
      x * ∫ y, w (x + s * y) ∂ν + s * ∫ y, y * w (x + s * y) ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint hwm hw1).const_mul x) (h1.const_mul s)]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hibp, integral_add (hint (measurable_deriv w) hw'b)
    (hint (F := fun y => deriv W y * w y) ((measurable_deriv W).mul hwm) hPb),
    funext fun y => (hasDerivAt_exp_neg_mul_sq b y).deriv, integral_const_mul] at hA
  linarith [mul_nonneg (sq_nonneg s) hodd]

/-- **The derivative in the starting point `x ≥ 0`** of the mean of `exp (-b z²)` at the end point
of a step is at most a negative constant times `x exp (-b (1 + s²) x²)`. -/
theorem hasDerivAt_integral_exp_neg_mul_sq_tilted_gaussianReal_le (hW : Differentiable ℝ W)
    (hL : ∀ y, |deriv W y| ≤ L) (hWe : W.Even) (hc : ConvexOn ℝ univ W) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (s : ℝ) :
    ∃ m, HasDerivAt (fun x => ∫ y, Real.exp (-(b * (x + s * y) ^ 2))
        ∂(gaussianReal 0 1).tilted fun y => W (x + s * y)) m x ∧
      m ≤ -(2 * b * x) * Real.exp (-(s ^ 2 * (4 * b + b * (1 + s ^ 2) * L ^ 2))) *
        Real.exp (-(b * (1 + s ^ 2) * x ^ 2)) := by
  have hw1 := abs_exp_neg_mul_sq_le_one hb
  have hwdiff : Differentiable ℝ fun y => Real.exp (-(b * y ^ 2)) := fun y =>
    (hasDerivAt_exp_neg_mul_sq b y).differentiableAt
  have hWm : Monotone (deriv W) := monotoneOn_univ.1 (hc.monotoneOn_deriv fun y _ => hW y)
  have hi : Integrable (fun y => Real.exp (W (x + s * y))) (gaussianReal 0 1) := by
    simpa only [zero_mul, one_mul] using integrable_exp_mul_comp_gaussianReal_of_isBigO
      hW.continuous.measurable (hW.lipschitzWith_of_abs_deriv_le hL).isBigO_one_add_abs 1 x s
  have hd := hasDerivAt_integral_tilted_comp_add (μ := gaussianReal 0 1) (t := 1) (Z := (s * ·))
    hW hL hwdiff hw1 (abs_deriv_exp_neg_mul_sq_le hb) (by fun_prop) (x := x)
    (by simpa only [one_mul] using hi)
  simp only [one_mul] at hd
  refine ⟨_, hd, ?_⟩
  have hcov := integral_mul_integral_le_integral_mul_comp_tilted_gaussianReal
    (φ := fun y => -Real.exp (-(b * y ^ 2))) (C := 1) (s := s) (x := x)
    hwdiff.continuous.measurable.neg (fun z z' h => neg_le_neg (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (sq_le_sq.2 h) hb)))) (fun y => (abs_neg _).trans_le (hw1 y))
    hWe.deriv hWm hL hWe (integrable_exp_comp_mul_add_mul hW hL s) hx
  have hJ := exp_neg_mul_sq_le_integral_tilted_gaussianReal hW hL hb x s
  have h1 := mul_integral_exp_neg_mul_sq_le hW hL hWe hc hb hx s
  simp only [neg_mul, integral_neg, mul_comm (Real.exp _) (deriv W _)] at hcov
  rw [funext fun y => (hasDerivAt_exp_neg_mul_sq b y).deriv, integral_const_mul]
  generalize ∫ y, (x + s * y) * Real.exp (-(b * (x + s * y) ^ 2))
    ∂(gaussianReal 0 1).tilted (fun y => W (x + s * y)) = A at *
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_right
    ((mul_nonneg hx ((Real.exp_pos _).le.trans hJ)).trans h1) (by positivity)
  have h2 : (1 + 2 * b * s ^ 2) * A ≤ Real.exp (2 * b * s ^ 2) * A :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * b * s ^ 2)]) hA0
  have h3 : x * (Real.exp (-(s ^ 2 * (4 * b + b * (1 + s ^ 2) * L ^ 2))) *
      Real.exp (-(b * (1 + s ^ 2) * x ^ 2))) ≤ A := by
    calc _ = Real.exp (-(2 * b * s ^ 2)) *
          (x * Real.exp (-(b * ((1 + s ^ 2) * (x ^ 2 + L ^ 2 * s ^ 2) + 2 * s ^ 2)))) := by
          rw [mul_left_comm (Real.exp _) x, ← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(2 * b * s ^ 2)) * (Real.exp (2 * b * s ^ 2) * A) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hJ hx).trans (h1.trans h2))
          (Real.exp_pos _).le
      _ = A := by
          rw [← mul_assoc, ← Real.exp_add]
          simp only [neg_add_cancel, Real.exp_zero, one_mul]
  linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * b)]

/-- **A lower bound of the increase in the starting point.** For `|x| ≤ |x'|`, the mean of
`exp (-b z²)` at the end point of a step with an even convex tilt `W` with `|W'| ≤ L` is smaller for
the starting point `x'`, by at least a constant times
`exp (-b (1 + s²) x²) - exp (-b (1 + s²) x'²)`. -/
theorem mul_exp_sub_exp_le_integral_tilted_gaussianReal_sub (hW : Differentiable ℝ W)
    (hL : ∀ y, |deriv W y| ≤ L) (hWe : W.Even)
    (hc : ConvexOn ℝ univ W) (hb : 0 ≤ b) (s : ℝ) (h : |x| ≤ |x'|) :
    Real.exp (-(s ^ 2 * (1 + 4 * b + b * (1 + s ^ 2) * L ^ 2))) *
        (Real.exp (-(b * (1 + s ^ 2) * x ^ 2)) - Real.exp (-(b * (1 + s ^ 2) * x' ^ 2))) ≤
      (∫ y, Real.exp (-(b * (x + s * y) ^ 2)) ∂(gaussianReal 0 1).tilted fun y => W (x + s * y)) -
        ∫ y, Real.exp (-(b * (x' + s * y) ^ 2))
          ∂(gaussianReal 0 1).tilted fun y => W (x' + s * y) := by
  set M : ℝ → ℝ := fun x => ∫ y, Real.exp (-(b * (x + s * y) ^ 2))
    ∂(gaussianReal 0 1).tilted fun y => W (x + s * y) with hM
  have hMe (x : ℝ) : M (-x) = M x := by
    simp only [hM, integral_tilted_eq_div]
    rw [← integral_neg_eq_self
        (fun y => Real.exp (-(b * (-x + s * y) ^ 2)) * Real.exp (W (-x + s * y))),
      ← integral_neg_eq_self (fun y => Real.exp (W (-x + s * y)))]
    simp only [mul_neg, ← neg_add, neg_sq, hWe.eq]
  have hMa (x : ℝ) : M |x| = M x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact hMe x
  set c := Real.exp (-(s ^ 2 * (4 * b + b * (1 + s ^ 2) * L ^ 2))) / (1 + s ^ 2) with hcd
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hd (y : ℝ) : HasDerivAt (fun x => c * Real.exp (-(b * (1 + s ^ 2) * x ^ 2)))
      (-(2 * b * y) * Real.exp (-(s ^ 2 * (4 * b + b * (1 + s ^ 2) * L ^ 2))) *
        Real.exp (-(b * (1 + s ^ 2) * y ^ 2))) y :=
    (((((hasDerivAt_pow 2 y).const_mul (b * (1 + s ^ 2))).fun_neg).exp).const_mul c).congr_deriv
      (by rw [hcd]; field_simp; ring)
  choose! m hm hm' using fun y (hy : 0 ≤ y) =>
    hasDerivAt_integral_exp_neg_mul_sq_tilted_gaussianReal_le hW hL hWe hc hb hy s
  have hanti : AntitoneOn (fun x => M x - c * Real.exp (-(b * (1 + s ^ 2) * x ^ 2))) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun y hy => ((hm y hy).fun_sub (hd y)).continuousAt.continuousWithinAt)
      (fun y hy => ((hm y (interior_subset hy)).fun_sub (hd y)).hasDerivWithinAt)
      fun y hy => sub_nonpos.2 (hm' y (interior_subset hy))
  have key := hanti (abs_nonneg x) (abs_nonneg x') h
  simp only [hMa, sq_abs] at key
  have hc1 : Real.exp (-(s ^ 2 * (1 + 4 * b + b * (1 + s ^ 2) * L ^ 2))) ≤ c := by
    rw [hcd, le_div_iff₀ h1s]
    refine (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (s ^ 2)] :
      1 + s ^ 2 ≤ Real.exp (s ^ 2)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  have hc2 : Real.exp (-(b * (1 + s ^ 2) * x' ^ 2)) ≤ Real.exp (-(b * (1 + s ^ 2) * x ^ 2)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (sq_le_sq.2 h) (by positivity)))
  have := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.2 hc2)
  linarith

/-! ### One step of a chain

These two statements have the same form before and after the step, with a larger number `b` and a
smaller constant in front, so they can be applied repeatedly. The number `B` is an upper bound of
all the numbers `b` that occur. -/

section Chain

variable {U G M : ℝ → ℝ} {a c t B : ℝ}

/-- **A Gaussian lower bound passes through a step.** If `G z ≥ a exp (-b z²)`, then the mean of `G`
at the end point of the step from `x` with the tilt `t U`, `|U'| ≤ L` and `t ∈ [0, 1]`, is at least
`a exp (-κ s²) exp (-b (1 + s²) x²)` with `κ = 1 + 4 B + B L²` for every `B ≥ b (1 + s²)`. -/
theorem mul_exp_neg_mul_sq_le_integral_tilted_gaussianReal (hU : Differentiable ℝ U)
    (hL : ∀ y, |deriv U y| ≤ L) (ht : t ∈ Icc (0 : ℝ) 1) (hGm : Measurable G) (hG : ∀ y, |G y| ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : b * (1 + s ^ 2) ≤ B)
    (h : ∀ y, a * Real.exp (-(b * y ^ 2)) ≤ G y) (x : ℝ) :
    a * Real.exp (-((1 + 4 * B + B * L ^ 2) * s ^ 2)) * Real.exp (-(b * (1 + s ^ 2) * x ^ 2)) ≤
      ∫ y, G (x + s * y) ∂(gaussianReal 0 1).tilted fun y => t * U (x + s * y) := by
  have hprob := isProbabilityMeasure_tilted (integrable_exp_mul_comp_gaussianReal_of_isBigO
    hU.continuous.measurable (hU.lipschitzWith_of_abs_deriv_le hL).isBigO_one_add_abs t x s)
  have h1 := exp_neg_mul_sq_le_integral_tilted_gaussianReal (W := fun y => t * U y) (L := L)
    (hU.const_mul _) (fun y => by
      rw [deriv_const_mul _ (hU y), abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hL y)) hb x s
  have h2 := integral_mono (μ := (gaussianReal 0 1).tilted fun y => t * U (x + s * y))
    (f := fun y => a * Real.exp (-(b * (x + s * y) ^ 2))) (g := fun y => G (x + s * y))
    (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) a (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))))
    (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C (ae_of_all _ fun y => hG _))
    fun y => h _
  rw [integral_const_mul] at h2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h1 ha).trans h2)
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha
  have hs := sq_nonneg s
  have hbs := mul_nonneg hb hs
  have h3 := mul_le_mul_of_nonneg_right hB (mul_nonneg (sq_nonneg L) hs)
  have h4 := mul_le_mul_of_nonneg_right (show b ≤ B by linarith) hs
  have h5 := mul_nonneg (show 0 ≤ B by linarith) hs
  ring_nf at h3 h4 h5 ⊢
  linarith

/-- **Growth in `|z|` passes through a step.** Suppose that `M z' - M z` is at least
`c (exp (-b z²) - exp (-b z'²))` for `|z| ≤ |z'|`. Then the means of `M` at the end points of the
steps from `x` and `x'` with the tilt `t U` have the same property with `b (1 + s²)` in place of `b`
and `c exp (-κ s²)` in place of `c`, where `κ = 1 + 4 B + B L²` and `B ≥ b (1 + s²)`. Here `U` is
even and convex with `|U'| ≤ L`, and `t ∈ [0, 1]`. -/
theorem mul_exp_sub_exp_le_integral_tilted_gaussianReal_sub_of_growth (hU : Differentiable ℝ U)
    (hL : ∀ y, |deriv U y| ≤ L) (hUe : U.Even) (hUc : ConvexOn ℝ univ U) (ht : t ∈ Icc (0 : ℝ) 1)
    (hMm : Measurable M) (hM : ∀ y, |M y| ≤ C) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hB : b * (1 + s ^ 2) ≤ B) (h : ∀ z z', |z| ≤ |z'| →
      c * (Real.exp (-(b * z ^ 2)) - Real.exp (-(b * z' ^ 2))) ≤ M z' - M z) (hx : |x| ≤ |x'|) :
    c * Real.exp (-((1 + 4 * B + B * L ^ 2) * s ^ 2)) *
        (Real.exp (-(b * (1 + s ^ 2) * x ^ 2)) - Real.exp (-(b * (1 + s ^ 2) * x' ^ 2))) ≤
      (∫ y, M (x' + s * y) ∂(gaussianReal 0 1).tilted fun y => t * U (x' + s * y)) -
        ∫ y, M (x + s * y) ∂(gaussianReal 0 1).tilted fun y => t * U (x + s * y) := by
  have hUm := hU.continuous.measurable
  have hUO := (hU.lipschitzWith_of_abs_deriv_le hL).isBigO_one_add_abs
  set w : ℝ → ℝ := fun y => Real.exp (-(b * y ^ 2)) with hw
  have hwm : Measurable w := by fun_prop
  have hw1 : ∀ y, |w y| ≤ 1 := abs_exp_neg_mul_sq_le_one hb
  -- the part that is nondecreasing in `|x|`
  have h1 := integral_tilted_mul_comp_add_mul_le_of_abs_le (A := fun y => M y + c * w y)
    (C := C + c) hUm hUO hUe (hMm.add (hwm.const_mul _)) (fun y => by
      refine (abs_add_le _ _).trans (add_le_add (hM y) ?_)
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (hw1 y))
    (fun y z hyz => by linarith [h y z hyz]) t s hx
  -- the explicit part
  have h2 := mul_exp_sub_exp_le_integral_tilted_gaussianReal_sub (W := fun y => t * U y) (L := L)
    (hU.const_mul _) (fun y => by
      rw [deriv_const_mul _ (hU y), abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hL y))
    (fun y => by simp only [hUe y]) (hUc.smul ht.1) hb s hx
  have hint (x : ℝ) {F : ℝ → ℝ} {c : ℝ} (hF : Measurable F) (hc : ∀ y, |F y| ≤ c) :
      Integrable (fun y => F (x + s * y))
        ((gaussianReal 0 1).tilted fun y => t * U (x + s * y)) := by
    have := isProbabilityMeasure_tilted
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hUm hUO t x s)
    exact .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) c (ae_of_all _ fun _ => hc _)
  rw [integral_add (hint x hMm hM) ((hint x hwm hw1).const_mul _),
    integral_add (hint x' hMm hM) ((hint x' hwm hw1).const_mul _), integral_const_mul,
    integral_const_mul] at h1
  have hw2 : 0 ≤ Real.exp (-(b * (1 + s ^ 2) * x ^ 2)) - Real.exp (-(b * (1 + s ^ 2) * x' ^ 2)) :=
    sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (sq_le_sq.2 hx)
      (by positivity))))
  have h4 : Real.exp (-((1 + 4 * B + B * L ^ 2) * s ^ 2)) ≤
      Real.exp (-(s ^ 2 * (1 + 4 * b + b * (1 + s ^ 2) * L ^ 2))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
    linarith [mul_le_mul_of_nonneg_right hB (sq_nonneg L), mul_nonneg hb (sq_nonneg s)]
  have h5 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h4 hw2).trans h2) hc
  rw [mul_assoc]
  linarith

end Chain

end ProbabilityTheory
