/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The distance of `E tanh²(√r Z)` from one

For a standard Gaussian `Z` the number `1 - E tanh²(√r Z) = E cosh⁻²(√r Z)` is at least of the
order `1 / (1 + √r)`: the event `|Z| ≤ 1 / (1 + √r)` has a probability of this order, and on it
`cosh⁻²(√r Z)` is bounded below. The estimate is elementary, and we know of no source for it.

## Main results

* `ProbabilityTheory.div_three_le_measureReal_gaussianReal_Icc`: `P(|Z| ≤ s) ≥ s / 3` for
  `s ∈ [0, 1]`.
* `ProbabilityTheory.one_div_le_one_sub_integral_tanh_sq_sqrt`:
  `1 / (9 (1 + √r)) ≤ 1 - E tanh²(Z √r)`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- A standard Gaussian variable lies in `[-s, s]` with probability at least `s / 3`, for
`s ∈ [0, 1]`. -/
theorem div_three_le_measureReal_gaussianReal_Icc {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s / 3 ≤ (gaussianReal 0 1).real (Icc (-s) s) := by
  have hpdf : ∀ x ∈ Icc (-s) s, (1 / 6 : ℝ) ≤ gaussianPDFReal 0 1 x := fun x hx => by
    have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 ((abs_le.2 hx).trans hs1)
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-x ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-x ^ 2 / 2)]
    have h2 : √(2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
    have h3 : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) h2
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    nlinarith [mul_le_mul h3 h1 (by norm_num) (by positivity)]
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  have h := setIntegral_ge_of_const_le_real measurableSet_Icc measure_Icc_lt_top.ne hpdf
    (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  linarith

/-- **`E tanh²(Z √r)` is away from one** by at least a multiple of `1 / (1 + √r)`. -/
theorem one_div_le_one_sub_integral_tanh_sq_sqrt (r : ℝ) :
    1 / (9 * (1 + √r)) ≤ 1 - ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  set s := (1 + √r)⁻¹ with hs
  have hr := Real.sqrt_nonneg r
  have hs0 : 0 ≤ s := by positivity
  have hi : Integrable (fun z => Real.tanh (z * √r) ^ 2) (gaussianReal 0 1) :=
    integrable_tanh_sq (fun z : ℝ => z * √r) (by fun_prop)
  have hind : ∀ z, (Icc (-s) s).indicator (fun _ => (1 / 3 : ℝ)) z ≤
      1 - Real.tanh (z * √r) ^ 2 := fun z => by
    by_cases hz : z ∈ Icc (-s) s
    · rw [indicator_of_mem hz]
      have hsr : s * √r ≤ 1 := by
        rw [hs, inv_mul_le_one₀ (by positivity)]
        linarith
      have hx : |z * √r| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hr]
        exact (mul_le_mul_of_nonneg_right (abs_le.2 hz) hr).trans hsr
      have hc : Real.cosh (z * √r) ^ 2 ≤ 3 := by
        refine (pow_le_pow_left₀ (Real.cosh_pos _).le
          (Real.cosh_le_exp_half_sq _) 2).trans ?_
        rw [← Real.exp_natCast_mul]
        refine (Real.exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans Real.exp_one_lt_three.le
        push_cast
        nlinarith [(sq_le_one_iff_abs_le_one (z * √r)).2 hx]
      have h1 : 1 - Real.tanh (z * √r) ^ 2 = (Real.cosh (z * √r) ^ 2)⁻¹ := by
        have := (Real.cosh_pos (z * √r)).ne'
        rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]
        field_simp
        ring
      rw [h1, one_div]
      exact inv_anti₀ (by positivity) hc
    · rw [indicator_of_notMem hz]
      exact sub_nonneg.2 (Real.tanh_sq_lt_one _).le
  have h := integral_mono (μ := gaussianReal 0 1)
    ((integrable_const (1 / 3 : ℝ)).indicator measurableSet_Icc) ((integrable_const 1).sub hi) hind
  simp only [Pi.sub_apply] at h
  rw [integral_indicator_const _ measurableSet_Icc, integral_sub (integrable_const 1) hi] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hmass := div_three_le_measureReal_gaussianReal_Icc hs0
    (inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 1 + √r))
  rw [show 1 / (9 * (1 + √r)) = s / 3 * (1 / 3) by rw [hs]; field_simp; ring]
  exact (mul_le_mul_of_nonneg_right hmass (by norm_num)).trans h

end ProbabilityTheory
