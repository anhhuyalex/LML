/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.CoshParameter
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedAbsMonotone
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The mean of `tanh²` of a Gaussian variable with a large mean

Let `X = h + w Z` with a standard Gaussian variable `Z`, let `a = w²` and `q = 𝔼 tanh² X`. This file
gives lower bounds of `q` for `h² ≥ a² + a`. They say that one of three linear functions of
`1 - q` is at most `q / a`:

* `3 / 4`, if `a ≤ 1 / 3`;
* `12 / 125 + 36 / 25 (1 - q)`, if `1 / 3 ≤ a ≤ 2`;
* `27 / 16 (1 - q)`, if `a ≥ 2`.

The three functions are upper bounds of `9 s² - 12 s³` at `s = 1 - q`; this is their use in
`GaussianCoshStepOverlap`.

The mean `q` is nondecreasing in `|h|`, so it is enough to take `h² = a² + a`, or `h² = a` in the
first case. In the other cases `1 - q` is, up to an explicit factor, the mean of
`cosh (θ x) / cosh² x` for a centered Gaussian variable `x` with the variance `a`, where
`θ² = 1 + 1 / a`. The bound `Real.cosh_mul_div_cosh_sq_le` gives an explicit function of
`√(1 + 2 a)`.

## Main results

* `ProbabilityTheory.integral_tanh_sq_le_of_abs_le`: `q` is nondecreasing in `|h|`.
* `ProbabilityTheory.integral_one_sub_tanh_sq_le`: the explicit upper bound of `1 - q`.
* `ProbabilityTheory.linear_bound_of_sq_add_le_sq`: the lower bound of `q`.
-/

public section

open MeasureTheory

/-- The Taylor polynomial of degree three is a lower bound of `exp` on the whole line. -/
theorem Real.one_add_add_sq_div_two_add_cube_div_six_le_exp (x : ℝ) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h2 (y : ℝ) : HasDerivAt (fun y => Real.exp y - (1 + y + y ^ 2 / 2))
      (Real.exp y - (1 + y)) y := by
    refine ((Real.hasDerivAt_exp y).sub (((hasDerivAt_id y).const_add 1).add
      ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv ?_
    push_cast
    ring
  have h3 (y : ℝ) : HasDerivAt (fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6))
      (Real.exp y - (1 + y + y ^ 2 / 2)) y := by
    refine ((Real.hasDerivAt_exp y).sub ((((hasDerivAt_id y).const_add 1).add
      ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv ?_
    push_cast
    ring
  have m2 : Monotone fun y => Real.exp y - (1 + y + y ^ 2 / 2) :=
    monotone_of_deriv_nonneg (fun y => (h2 y).differentiableAt) fun y => by
      rw [(h2 y).deriv]; linarith [Real.add_one_le_exp y]
  have hc : ContinuousOn (fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) Set.univ :=
    fun y _ => (h3 y).continuousAt.continuousWithinAt
  have key : Real.exp 0 - (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6) ≤
      Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
    rcases le_total 0 x with hx | hx
    · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hc.mono (Set.subset_univ _))
        (fun y _ => (h3 y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        Set.self_mem_Ici hx hx
      rw [interior_Ici, Set.mem_Ioi] at hy
      rw [(h3 y).deriv]
      simpa using m2 hy.le
    · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (hc.mono (Set.subset_univ _))
        (fun y _ => (h3 y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        hx Set.self_mem_Iic hx
      rw [interior_Iic, Set.mem_Iio] at hy
      rw [(h3 y).deriv]
      simpa using m2 hy.le
  norm_num at key
  linarith

namespace ProbabilityTheory

variable {h h' w : ℝ}

/-- The mean `𝔼 tanh² (h + w Z)` is nondecreasing in `|h|`. -/
theorem integral_tanh_sq_le_of_abs_le (hh : |h| ≤ |h'|) :
    ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ z, Real.tanh (h' + w * z) ^ 2 ∂gaussianReal 0 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using sq_le_sq.2 (Real.abs_tanh_le_abs_tanh.2 hh)
  have heven : Function.Even fun x => Real.tanh x ^ 2 := fun x => by
    simp only [Real.tanh_neg, neg_sq]
  have hi := integrable_exp_mul_comp_affine_gaussianReal (m := 0) (v := 1)
    (A := fun x => Real.tanh x ^ 2) (by fun_prop) Real.abs_tanh_sq_le_one w
  rcases hh.lt_or_eq with h1 | h1
  · exact (integral_comp_add_mul_gaussianReal_lt_of_abs_lt (A := fun x => Real.tanh x ^ 2) heven
      (fun x y hxy => sq_lt_sq.2 (Real.abs_tanh_lt_abs_tanh.2 hxy)) hw hi h1).le
  · have h0 : ∀ a, Integrable (fun y => Real.exp (a * y) * Real.tanh (w * y) ^ 2)
        (gaussianReal 0 1) := fun a => by simpa using hi 0 a
    rw [integral_comp_add_mul_gaussianReal_of_even (B := fun x => Real.tanh x ^ 2) heven hw h h0,
      integral_comp_add_mul_gaussianReal_of_even (B := fun x => Real.tanh x ^ 2) heven hw h' h0]
    have e (y : ℝ) : Real.cosh (h / w * y) = Real.cosh (h' / w * y) := by
      have : |h / w * y| = |h' / w * y| := by simp only [abs_mul, abs_div, h1]
      rw [← Real.cosh_abs, this, Real.cosh_abs]
    simp only [e, div_pow, sq_eq_sq_iff_abs_eq_abs h h' |>.2 h1, le_refl]

/-- **An explicit upper bound of `𝔼 (1 - tanh² (h + w Z))`** for `θ = h / w²` with
`1 ≤ θ² ≤ 4`. -/
theorem integral_one_sub_tanh_sq_le (hw : w ≠ 0) (h1 : 1 ≤ (h / w ^ 2) ^ 2)
    (h2 : (h / w ^ 2) ^ 2 ≤ 4) :
    ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ∂gaussianReal 0 1 ≤
      Real.exp (-((h / w) ^ 2 / 2)) * ((h / w ^ 2) ^ 2 / 2 +
        (1 - (h / w ^ 2) ^ 2 / 2) * (√(1 + 2 * w ^ 2))⁻¹) := by
  have hi := integrable_exp_mul_comp_affine_gaussianReal (m := 0) (v := 1)
    (A := fun x => 1 - Real.tanh x ^ 2) (by fun_prop) Real.abs_one_sub_tanh_sq_le w 0
  simp only [zero_add] at hi
  rw [integral_comp_add_mul_gaussianReal_of_even (B := fun x => 1 - Real.tanh x ^ 2)
    (fun x => by simp only [Real.tanh_neg, neg_sq]) hw h hi]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hl : -w ^ 2 < 1 / 2 := by linarith [sq_nonneg w]
  have e : ∫ z, Real.exp (-(w * z) ^ 2) ∂gaussianReal 0 1 = (√(1 + 2 * w ^ 2))⁻¹ := by
    have h3 := integral_exp_mul_sq_add_mul_gaussianReal hl 0
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, Real.exp_zero, mul_one, mul_neg, sub_neg_eq_add] at h3
    rw [← h3]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [mul_pow, neg_mul]
  have hie : Integrable (fun z => Real.exp (-(w * z) ^ 2)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      exact neg_nonpos.2 (sq_nonneg _))
  rw [← e, ← integral_const_mul]
  have hc := (integrable_const (μ := gaussianReal 0 1) ((h / w ^ 2) ^ 2 / 2))
  rw [show (h / w ^ 2) ^ 2 / 2 = ∫ _z, (h / w ^ 2) ^ 2 / 2 ∂gaussianReal 0 1 by simp,
    ← integral_add hc (by simpa using hie.const_mul _)]
  simp only [integral_const, probReal_univ, one_smul]
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (Real.cosh_pos _).le
    (sub_nonneg.2 (Real.tanh_sq_lt_one _).le)) (hc.add (hie.const_mul _)) (.of_forall fun z => ?_)
  refine le_trans (le_of_eq ?_) (Real.cosh_mul_div_cosh_sq_le h1 h2 (w * z))
  dsimp only
  have hz := (Real.cosh_pos (w * z)).ne'
  rw [show h / w ^ 2 * (w * z) = h / w * z by field_simp, Real.tanh_eq_sinh_div_cosh, div_pow,
    Real.sinh_sq]
  field_simp
  ring

/-- The explicit bound in terms of `v = √(1 + 2 a)`, at `θ² = 1 + 1 / a`. -/
private theorem explicit_bound_eq {a : ℝ} (ha : 0 < a) :
    (1 + 1 / a) / 2 + (1 - (1 + 1 / a) / 2) * (√(1 + 2 * a))⁻¹ =
      (√(1 + 2 * a) ^ 2 + 2 * √(1 + 2 * a) + 3) / (2 * √(1 + 2 * a) * (√(1 + 2 * a) + 1)) := by
  have h1 : √(1 + 2 * a) ^ 2 = 1 + 2 * a := Real.sq_sqrt (by linarith)
  have h2 : 1 < √(1 + 2 * a) := Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨v, hv⟩ : ∃ v, v = √(1 + 2 * a) := ⟨_, rfl⟩
  rw [← hv] at h1 h2 ⊢
  obtain rfl : a = (v ^ 2 - 1) / 2 := by linarith
  have h3 : v - 1 ≠ 0 := by linarith
  have h4 : v + 1 ≠ 0 := by linarith
  have h5 : v ≠ 0 := by linarith
  rw [show v ^ 2 - 1 = (v - 1) * (v + 1) by ring]
  field_simp
  ring

/-- The numerical inequality in the middle range. The polynomial is written as a combination of
products of powers of `7 v - 9` and `9 - 4 v` with positive coefficients. -/
private theorem poly_pos {v : ℝ} (h1 : 9 / 7 ≤ v) (h2 : v ≤ 9 / 4) :
    (v ^ 2 + 2 * v + 3) * (1 + 36 / 25 * ((v ^ 2 - 1) / 2)) ≤
      2 * v * (v + 1) * (1359 / 500 * (1 + (v ^ 2 - 3) / 4 + ((v ^ 2 - 3) / 4) ^ 2 / 2 +
        ((v ^ 2 - 3) / 4) ^ 3 / 6)) * (1 - 12 / 125 * ((v ^ 2 - 1) / 2)) := by
  have hA : 0 ≤ 7 * v - 9 := by linarith
  have hB : 0 ≤ 9 - 4 * v := by linarith
  rw [← sub_nonneg]
  have e : 2 * v * (v + 1) * (1359 / 500 * (1 + (v ^ 2 - 3) / 4 + ((v ^ 2 - 3) / 4) ^ 2 / 2 +
        ((v ^ 2 - 3) / 4) ^ 3 / 6)) * (1 - 12 / 125 * ((v ^ 2 - 1) / 2)) -
      (v ^ 2 + 2 * v + 3) * (1 + 36 / 25 * ((v ^ 2 - 1) / 2)) =
      (1 / 274521509459532000000) * (158567987287424 * ((7 * v - 9) ^ 0 * (9 - 4 * v) ^ 10) +
        714780939752024 * ((7 * v - 9) ^ 1 * (9 - 4 * v) ^ 9) +
        1238789755126368 * ((7 * v - 9) ^ 2 * (9 - 4 * v) ^ 8) +
        959755860518820 * ((7 * v - 9) ^ 3 * (9 - 4 * v) ^ 7) +
        258597950978940 * ((7 * v - 9) ^ 4 * (9 - 4 * v) ^ 6) +
        104758961011830 * ((7 * v - 9) ^ 5 * (9 - 4 * v) ^ 5) +
        384800368636176 * ((7 * v - 9) ^ 6 * (9 - 4 * v) ^ 4) +
        435328724591061 * ((7 * v - 9) ^ 7 * (9 - 4 * v) ^ 3) +
        225294579746163 * ((7 * v - 9) ^ 8 * (9 - 4 * v) ^ 2) +
        57330976892726 * ((7 * v - 9) ^ 9 * (9 - 4 * v) ^ 1) +
        5838686111390 * ((7 * v - 9) ^ 10 * (9 - 4 * v) ^ 0)) := by ring
  rw [e]
  positivity

/-- The explicit bound of `1 - q` is small enough for `1 / 3 ≤ a ≤ 2`. -/
private theorem linear_bound_middle {a : ℝ} (h1 : 1 / 3 ≤ a) (h2 : a ≤ 2) :
    a * (12 / 125 + 36 / 25 * (Real.exp (-((a + 1) / 2)) *
      ((1 + 1 / a) / 2 + (1 - (1 + 1 / a) / 2) * (√(1 + 2 * a))⁻¹))) ≤
      1 - Real.exp (-((a + 1) / 2)) *
        ((1 + 1 / a) / 2 + (1 - (1 + 1 / a) / 2) * (√(1 + 2 * a))⁻¹) := by
  rw [explicit_bound_eq (by linarith)]
  have hv2 : √(1 + 2 * a) ^ 2 = 1 + 2 * a := Real.sq_sqrt (by linarith)
  have hv1 : 9 / 7 ≤ √(1 + 2 * a) := Real.le_sqrt_of_sq_le (by linarith)
  have hv3 : √(1 + 2 * a) ≤ 9 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨v, hv⟩ : ∃ v, v = √(1 + 2 * a) := ⟨_, rfl⟩
  rw [← hv] at hv1 hv2 hv3 ⊢
  have hv0 : 0 < 2 * v * (v + 1) := by positivity
  have hexp : 1359 / 500 * (1 + (v ^ 2 - 3) / 4 + ((v ^ 2 - 3) / 4) ^ 2 / 2 +
      ((v ^ 2 - 3) / 4) ^ 3 / 6) ≤ Real.exp ((a + 1) / 2) := by
    rw [show (a + 1) / 2 = 1 + (v ^ 2 - 3) / 4 by rw [hv2]; ring, Real.exp_add]
    refine (mul_le_mul_of_nonneg_left
      (Real.one_add_add_sq_div_two_add_cube_div_six_le_exp _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [Real.exp_one_gt_d9]
  have h3 : (v ^ 2 + 2 * v + 3) * (1 + 36 / 25 * a) ≤
      2 * v * (v + 1) * Real.exp ((a + 1) / 2) * (1 - 12 / 125 * a) := by
    have h := poly_pos hv1 hv3
    rw [show (v ^ 2 - 1) / 2 = a by rw [hv2]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hv0.le)
      (by linarith))
  have h4 : Real.exp (-((a + 1) / 2)) * ((v ^ 2 + 2 * v + 3) / (2 * v * (v + 1))) *
      (1 + 36 / 25 * a) ≤ 1 - 12 / 125 * a := by
    have e : Real.exp (-((a + 1) / 2)) * ((v ^ 2 + 2 * v + 3) / (2 * v * (v + 1))) *
        (1 + 36 / 25 * a) = (v ^ 2 + 2 * v + 3) * (1 + 36 / 25 * a) /
          (2 * v * (v + 1) * Real.exp ((a + 1) / 2)) := by
      rw [Real.exp_neg]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The explicit bound of `1 - q` is small enough for `a ≥ 2`. -/
private theorem linear_bound_large {a : ℝ} (h2 : 2 ≤ a) :
    a * (27 / 16 * (Real.exp (-((a + 1) / 2)) *
      ((1 + 1 / a) / 2 + (1 - (1 + 1 / a) / 2) * (√(1 + 2 * a))⁻¹))) ≤
      1 - Real.exp (-((a + 1) / 2)) *
        ((1 + 1 / a) / 2 + (1 - (1 + 1 / a) / 2) * (√(1 + 2 * a))⁻¹) := by
  have hR : (1 + 1 / a) / 2 + (1 - (1 + 1 / a) / 2) * (√(1 + 2 * a))⁻¹ ≤ 1 := by
    have h3 : (√(1 + 2 * a))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
    have h4 : 1 / a ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - (1 + 1 / a) / 2)
    linarith
  have hE : 1 + 27 / 16 * a ≤ Real.exp ((a + 1) / 2) := by
    have h3 := Real.add_one_le_exp ((a - 2) / 2)
    have h4 : (4.4 : ℝ) ≤ Real.exp (3 / 2) :=
      le_trans (by norm_num) (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 6)
    rw [show (a + 1) / 2 = 3 / 2 + (a - 2) / 2 by ring, Real.exp_add]
    have h5 := mul_le_mul h4 h3 (by linarith) (Real.exp_pos _).le
    linarith
  have h6 := mul_le_mul_of_nonneg_left hR (Real.exp_pos (-((a + 1) / 2))).le
  have h7 : Real.exp (-((a + 1) / 2)) * (1 + 27 / 16 * a) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  have h8 := mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 1 + 27 / 16 * a)
  linarith

/-- The case of a small variance: `(3 / 4) w² ≤ 𝔼 tanh² (h + w Z)` for `h² ≥ w²` and
`w² ≤ 1 / 3`. -/
private theorem three_quarters_mul_sq_le (hh : w ^ 2 ≤ h ^ 2) (hw : w ^ 2 ≤ 1 / 3) :
    w ^ 2 * (3 / 4) ≤ ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 := by
  refine le_trans ?_ (integral_tanh_sq_le_of_abs_le (h := w) (sq_le_sq.1 hh))
  have hp (n : ℕ) (c : ℝ) : Integrable (fun z : ℝ => c * z ^ n) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 n).const_mul c
  have hm : Integrable (fun z => Real.tanh (w + w * z) ^ 2) (gaussianReal 0 1) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (.of_forall fun z => Real.abs_tanh_sq_le_one _)
  have e1 : ∫ z : ℝ, z ^ 1 ∂gaussianReal 0 1 = 0 := by simp
  have e3 : ∫ z : ℝ, z ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa using integral_pow_add_two_gaussianReal 1
  have e (z : ℝ) : 2 / 3 * (w + w * z) ^ 2 - 1 / 6 * (w + w * z) ^ 4 =
      (2 / 3 * w ^ 2 - 1 / 6 * w ^ 4) * z ^ 0 + (4 / 3 * w ^ 2 - 2 / 3 * w ^ 4) * z ^ 1 +
        (2 / 3 * w ^ 2 - w ^ 4) * z ^ 2 + -(2 / 3 * w ^ 4) * z ^ 3 + -(1 / 6 * w ^ 4) * z ^ 4 := by
    ring
  have h1 := integral_mono (((((hp 0 _).add (hp 1 _)).add (hp 2 _)).add (hp 3 _)).add (hp 4 _)) hm
    fun z => (e z).symm.trans_le (Real.two_thirds_mul_sq_sub_le_tanh_sq (w + w * z))
  rw [integral_add' ((((hp 0 _).add (hp 1 _)).add (hp 2 _)).add (hp 3 _)) (hp 4 _),
    integral_add' (((hp 0 _).add (hp 1 _)).add (hp 2 _)) (hp 3 _),
    integral_add' ((hp 0 _).add (hp 1 _)) (hp 2 _), integral_add' (hp 0 _) (hp 1 _)] at h1
  simp only [integral_const_mul, e1, e3, integral_sq_gaussianReal_zero_one,
    integral_pow_four_gaussianReal_zero_one, pow_zero, integral_const, probReal_univ,
    one_smul] at h1
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg w)
  linarith [sq_nonneg w]

/-- **A lower bound of `q = 𝔼 tanh² (h + w Z)` for a large mean:** if `h² ≥ w⁴ + w²`, then one of
three linear functions of `1 - q` is at most `q / w²`. Each of the three functions is an upper bound
of `9 s² - 12 s³` for `0 ≤ s ≤ 1`, at `s = 1 - q`. -/
theorem linear_bound_of_sq_add_le_sq (hw : w ≠ 0) (hh : (w ^ 2) ^ 2 + w ^ 2 ≤ h ^ 2) {q : ℝ}
    (hq : ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 = q) :
    w ^ 2 * (3 / 4) ≤ q ∨ w ^ 2 * (12 / 125 + 36 / 25 * (1 - q)) ≤ q ∨
      w ^ 2 * (27 / 16 * (1 - q)) ≤ q := by
  have ha : 0 < w ^ 2 := by positivity
  rcases le_total (w ^ 2) (1 / 3) with h1 | h1
  · exact .inl (hq ▸ three_quarters_mul_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans hh) h1)
  have h0 : √((w ^ 2) ^ 2 + w ^ 2) ^ 2 = (w ^ 2) ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hθ : (√((w ^ 2) ^ 2 + w ^ 2) / w ^ 2) ^ 2 = 1 + 1 / w ^ 2 := by
    rw [div_pow, h0]; field_simp
  have hθ' : (√((w ^ 2) ^ 2 + w ^ 2) / w) ^ 2 = w ^ 2 + 1 := by
    rw [div_pow, h0]; field_simp
  have h3 : 1 / w ^ 2 ≤ 3 := (div_le_iff₀ ha).2 (by linarith)
  have h4 := integral_one_sub_tanh_sq_le (h := √((w ^ 2) ^ 2 + w ^ 2)) hw
    (by rw [hθ]; linarith [one_div_pos.2 ha]) (by rw [hθ]; linarith)
  have hm : Integrable (fun z => Real.tanh (√((w ^ 2) ^ 2 + w ^ 2) + w * z) ^ 2)
      (gaussianReal 0 1) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (.of_forall fun z => Real.abs_tanh_sq_le_one _)
  have h5 := integral_tanh_sq_le_of_abs_le (w := w) (h := √((w ^ 2) ^ 2 + w ^ 2)) (h' := h)
    (sq_le_sq.1 (h0.trans_le hh))
  rw [hq] at h5
  rw [integral_sub (integrable_const _) hm, hθ, hθ'] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  right
  rcases le_total (w ^ 2) 2 with h2 | h2
  · left
    have h6 := linear_bound_middle h1 h2
    have := mul_le_mul_of_nonneg_left (h4.trans' (sub_le_sub_left h5 1)) ha.le
    linarith
  · right
    have h6 := linear_bound_large h2
    have := mul_le_mul_of_nonneg_left (h4.trans' (sub_le_sub_left h5 1)) ha.le
    linarith

end ProbabilityTheory
