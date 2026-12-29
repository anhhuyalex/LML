/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshLowerBound
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Ising entropy of a path and of its mean

The Ising entropy `S(q)` of a path is the supremum over field paths `h` of `ℓ(h) + ½ ∫₀¹ h q`. This
file bounds it from below by trial fields.

Let `c` be the mean of the path `q`, and let `r ≥ 0` solve `c = 𝔼 tanh² (z √r)`. At the constant
path `c` the supremum is attained at the constant field `r`. The trial field `r + (q - c)` has the
pairing `½ (r c + Var q)` with `q`, and the field functional loses at most `¼ Var q`, because the
second derivatives in the recursion of `log cosh` are in `[0, 1]`. So `S(q) ≥ S(c) + ¼ Var q`.

## Main results

* `SpinGlasses.isingFieldFunctional_integral_sub_le`: `ℓ(h) ≥ ℓ(mean h) - ¼ Var h`.
* `SpinGlasses.exists_integral_tanh_sq_sqrt_eq`: every `c ∈ [0, 1)` is `𝔼 tanh² (z √r)` for one
  `r ≥ c`.
* `SpinGlasses.isingEntropy_const_add_variance_le`: `S(q) ≥ S(mean q) + ¼ Var q`.
* `SpinGlasses.integral_sq_div_four_le_isingEntropy`: `S(q) ≥ ¼ ∫ q²`.
* `SpinGlasses.sq_integral_div_four_le_isingEntropy`: `S(q) ≥ ¼ (mean q)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {k : ℕ} {ζ h q : ℕ → ℝ} {c : ℝ}

/-- All functions in the recursion of `log cosh` with weights in `[0, 1]` have a second derivative
of absolute value at most `1`. -/
theorem abs_deriv_deriv_parisiRecursion_log_cosh_sub_le (a : ℝ) (r : ℕ) (ζ δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion (fun x => Real.log (Real.cosh x) - a) r ζ δ)) x| ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds a
  refine abs_deriv_deriv_parisiRecursion_le h1 h2 h3 h4 (fun x => (abs_le.1 (h4 x)).1) (fun x => ?_)
    δ hζ x
  have e : (deriv fun x => Real.log (Real.cosh x) - a) = Real.tanh :=
    funext fun x => ((Real.hasDerivAt_log_cosh x).sub_const a).deriv
  rw [e, (Real.hasDerivAt_tanh_one_sub_sq x).deriv, sub_add_cancel]

/-- **The field functional of a path and of its mean:** `ℓ(h) ≥ ℓ(c) - ¼ ∫ (h - c)²`, where `c` is
the mean of the field path `h`. -/
theorem isingFieldFunctional_integral_sub_le (hh : IsStepPath k ζ h)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ h u) :
    isingFieldFunctional 1 (fun p => p) κ[c] -
      (∫ u in (0 : ℝ)..1, (stepPath k ζ h u - c) ^ 2) / 4 ≤ isingFieldFunctional k ζ h := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (h k / 2)
  have hcm : c ∈ Icc 0 (h k) := hc ▸ hh.integral_mem_Icc
  have hV := stepPathRecursion_integral_sub_le h1 h2 h3 h4
    (fun r ζ δ hζ _ => abs_deriv_deriv_parisiRecursion_log_cosh_sub_le _ r ζ δ hζ) hh le_rfl hc
  rw [isingFieldFunctional_eq_stepPathRecursion (isStepPath_const hcm.1) (T := h k)
    (by simpa using hcm.2), isingFieldFunctional_eq_stepPathRecursion hh le_rfl]
  linarith

/-- **Every number `c ∈ [0, 1)` is the overlap `𝔼 tanh² (z √r)` of a constant field** `r ≥ c`. -/
theorem exists_integral_tanh_sq_sqrt_eq (hc : c ∈ Ico (0 : ℝ) 1) :
    ∃ r, c ≤ r ∧ ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 = c := by
  have hlim : Tendsto (fun r : ℝ => ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) atTop
      (𝓝 (∫ _z : ℝ, 1 ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun r => by fun_prop) (.of_forall fun r => .of_forall fun z => ?_)
      (integrable_const _) ?_
    · rw [Real.norm_eq_abs]; exact Real.abs_tanh_sq_le_one _
    · have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      filter_upwards [Measure.ae_ne (gaussianReal 0 1) 0] with z hz
      have h1 : Tendsto (fun r : ℝ => Real.tanh |z * √r| ^ 2) atTop (𝓝 (1 ^ 2)) := by
        refine (Real.tendsto_tanh_atTop.comp ?_).pow 2
        simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.tendsto_sqrt_atTop.const_mul_atTop (abs_pos.2 hz)
      simpa only [← Real.abs_tanh, sq_abs, one_pow] using h1
  rw [integral_const, probReal_univ, one_smul] at hlim
  obtain ⟨R, hR, hR0⟩ := ((hlim.eventually_const_le hc.2).and (eventually_ge_atTop 0)).exists
  obtain ⟨r, hr, hrc⟩ := intermediate_value_Icc hR0
    (continuous_integral_tanh_sq_sqrt (gaussianReal 0 1)).continuousOn
    ⟨by simpa using hc.1, hR⟩
  exact ⟨r, hrc ▸ integral_tanh_sq_sqrt_le hr.1, hrc⟩

/-- The overlap `𝔼 tanh² (√r Z)` is less than `1`. -/
theorem integral_tanh_sq_sqrt_lt_one {r : ℝ} (hr : 0 ≤ r) :
    ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 < 1 :=
  (strictMonoOn_integral_tanh_sq_sqrt (mem_Ici.2 hr) (mem_Ici.2 (by linarith))
    (lt_add_one r)).trans_le (integral_tanh_sq_sqrt_mem_Icc _).2

/-- **The entropy of a path and of its mean:** `S(c) + ¼ ∫ (q - c)² ≤ S(q)`, where `c < 1` is the
mean of the step path `q`. -/
theorem isingEntropy_const_add_variance_le (hq : IsStepPath k ζ q)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) (hc1 : c < 1) :
    isingEntropy (stepPath 1 (fun p => p) κ[c]) +
        (((∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2) / 4 : ℝ) : EReal) ≤
      isingEntropy (stepPath k ζ q) := by
  have hc0 : 0 ≤ c := hc ▸ hq.integral_mem_Icc.1
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hc0, hc1⟩
  have hr0 := hc0.trans hcr
  -- the trial field
  have hh := hq.add_const (sub_nonneg.2 hcr)
  have e (g : ℝ → ℝ → ℝ) : ∫ u in (0 : ℝ)..1, g (stepPath k ζ (fun p => if p = 0 then 0 else
      q p + (r - c)) u) u = ∫ u in (0 : ℝ)..1, g (stepPath k ζ q u + (r - c)) u :=
    integral_congr_of_eqOn_Ico (fun u hu => by rw [hq.stepPath_add_const _ hu.1])
      (left_mem_Icc.2 zero_le_one)
  have h1 : r = ∫ u in (0 : ℝ)..1, stepPath k ζ (fun p => if p = 0 then 0 else
      q p + (r - c)) u := by
    have h := hq.integral_quadratic 0 1 (r - c)
    simp only [zero_mul, zero_add, one_mul, ← hc, add_sub_cancel] at h
    rw [e fun x _ => x, h]
  have h2 := isingFieldFunctional_integral_sub_le hh h1
  rw [e fun x _ => (x - r) ^ 2] at h2
  simp only [show ∀ x : ℝ, x + (r - c) - r = x - c from fun x => by ring] at h2
  refine le_trans ?_ (le_isingEntropy _ hh)
  have h3 := hq.integral_quadratic 1 (r - c) 0
  have hmul : (fun u => (stepPath k ζ q u + (r - c)) * stepPath k ζ q u) =
      fun u => 1 * stepPath k ζ q u ^ 2 + (r - c) * stepPath k ζ q u + 0 := funext fun u => by ring
  rw [e fun x u => x * stepPath k ζ q u, isingEntropy_const hr0 hr.symm, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  rw [hmul, h3, ← hc]
  have h4 := hq.integral_sub_sq hc
  linarith

/-- The field functional at a constant field `c ≥ 0` is at least `-c² / 4`. -/
theorem neg_sq_div_four_le_isingFieldFunctional_const (hc0 : 0 ≤ c) :
    -(c ^ 2 / 4) ≤ isingFieldFunctional 1 (fun p => p) κ[c] := by
  rw [isingFieldFunctional_of_one_interval (isStepPath_const hc0)]
  simp only [one_ne_zero, ite_false]
  have h2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have h4 := TauCeti.integrable_pow_gaussianReal 0 1 4
  have h5 : c / 2 - c ^ 2 / 4 ≤ ∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 := by
    calc c / 2 - c ^ 2 / 4 = ∫ x, (c / 2 * x ^ 2 - c ^ 2 / 12 * x ^ 4) ∂gaussianReal 0 1 := by
          rw [integral_sub (h2.const_mul _) (h4.const_mul _), integral_const_mul,
            integral_const_mul]
          rw [integral_sq_gaussianReal_zero_one, integral_pow_four_gaussianReal_zero_one]
          ring
      _ ≤ _ := by
          refine integral_mono ((h2.const_mul _).sub (h4.const_mul _))
            (by simpa using integrable_log_cosh_affine_gaussianReal √c 0) fun x => ?_
          refine le_trans (le_of_eq ?_) (Real.sq_half_sub_pow_four_le_log_cosh (√c * x))
          have e : √c ^ 4 = c ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc0]
          rw [mul_pow, mul_pow, Real.sq_sqrt hc0, e]
          ring
  linarith

/-- **A lower bound of the entropy by the second moment of the path:** `¼ ∫ q² ≤ S(q)`. The trial
field is the path itself. -/
theorem integral_sq_div_four_le_isingEntropy (hq : IsStepPath k ζ q) :
    (((∫ u in (0 : ℝ)..1, stepPath k ζ q u ^ 2) / 4 : ℝ) : EReal) ≤
      isingEntropy (stepPath k ζ q) := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_isingEntropy _ hq)
  have h1 := isingFieldFunctional_integral_sub_le hq rfl
  have h2 := neg_sq_div_four_le_isingFieldFunctional_const hq.integral_mem_Icc.1
  rw [hq.integral_sub_sq rfl] at h1
  simp only [← sq]
  linarith

/-- **A lower bound of the entropy by the mean of the path:** `c² / 4 ≤ S(q)`. -/
theorem sq_integral_div_four_le_isingEntropy (hq : IsStepPath k ζ q)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    ((c ^ 2 / 4 : ℝ) : EReal) ≤ isingEntropy (stepPath k ζ q) := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (integral_sq_div_four_le_isingEntropy hq)
  have h1 := hq.integral_sub_sq hc
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  linarith

end SpinGlasses
