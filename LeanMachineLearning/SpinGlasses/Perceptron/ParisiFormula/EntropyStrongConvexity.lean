/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.LogCoshFourthMoment
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyCoercivity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationEntropy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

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
* `SpinGlasses.isingEntropy_eq_top_of_one_le_integral`: the entropy is infinite if the mean of the
  path is at least `1`.
* `SpinGlasses.IsMonotonePath.isingEntropy_const_add_variance_le`: `S(q) ≥ S(mean q) + ¼ Var q`.
* `SpinGlasses.IsMonotonePath.integral_sq_div_four_add_le_isingEntropy`,
  `SpinGlasses.IsMonotonePath.integral_sq_div_four_le_isingEntropy`: `S(q) ≥ ¼ ∫ q²`, with a
  positive gap for `q ≠ 0`.
* `SpinGlasses.IsMonotonePath.sq_integral_div_four_le_isingEntropy`: `S(q) ≥ ¼ (mean q)²`.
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

/-! ### Monotone paths -/

section MonotonePath

variable {T : ℝ} {q h : ℝ → ℝ}

/-- The entropy of the step path with the constant value `c`. -/
theorem isingEntropy_stepPath_const (c : ℝ) :
    isingEntropy (stepPath 1 (fun p => p) κ[c]) = isingEntropy fun _ => c :=
  isingEntropy_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ hu =>
    stepPath_const c hu.1.le)

/-- **The entropy is infinite if the integral of the path is at least** `1`. -/
theorem isingEntropy_eq_top_of_one_le_integral {q : ℝ → ℝ} (hq : 1 ≤ ∫ u in (0 : ℝ)..1, q u) :
    isingEntropy q = ⊤ := by
  rw [← stepPathConjugate_magnetizationFieldFunctional_zero]
  exact stepPathConjugate_magnetization_eq_top (by simp) hq

/-- The entropy of a constant path `c = 𝔼 tanh² (z √r)`, with the constant field `r`. -/
theorem isingEntropy_const_eq {r : ℝ} (hr : 0 ≤ r)
    (hc : ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 = c) :
    isingEntropy (fun _ => c) =
      ((monotoneFieldFunctional (fun _ => r) + r * c / 2 : ℝ) : EReal) := by
  rw [← isingFieldFunctional_const_eq hr, ← isingEntropy_const hr hc.symm,
    isingEntropy_stepPath_const]

/-- **The entropy of a constant path as an integral:** at `c = 𝔼 tanh² (z √r)` it is
`𝔼 log cosh (√r z) - r (1 - c) / 2`. -/
theorem isingEntropy_const_eq_integral {r : ℝ} (hr : 0 ≤ r)
    (hc : ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 = c) :
    isingEntropy (fun _ => c) = ((∫ x, Real.log (Real.cosh (√r * x)) ∂gaussianReal 0 1 -
      r * (1 - c) / 2 : ℝ) : EReal) := by
  rw [isingEntropy_const_eq hr hc, ← isingFieldFunctional_const_eq hr,
    isingFieldFunctional_of_one_interval (isStepPath_const hr)]
  simp only [one_ne_zero, ite_false]
  congr 1
  ring

/-- **The field functional of a monotone path and of its mean:** `ℓ(h) ≥ ℓ(m) - ¼ ∫ (h - m)²`, where
`m` is the mean of the path `h`. -/
theorem IsMonotonePath.monotoneFieldFunctional_integral_sub_le (hh : IsMonotonePath T h) :
    monotoneFieldFunctional (fun _ => ∫ v in (0 : ℝ)..1, h v) -
      (∫ u in (0 : ℝ)..1, (h u - ∫ v in (0 : ℝ)..1, h v) ^ 2) / 4 ≤ monotoneFieldFunctional h := by
  obtain ⟨ξ, p, -, hp, -, hlim, -⟩ := hh.exists_seq_isStepPath
  have hpm := fun n => (hp n).1.isMonotonePath (hp n).2.1
  have ha := hh.tendsto_integral hpm hlim
  have hac := (ha.sub_const (∫ v in (0 : ℝ)..1, h v)).abs
  rw [sub_self, abs_zero] at hac
  refine le_of_tendsto_of_tendsto' ((tendsto_monotoneFieldFunctional_of_tendsto_integral
    (fun n => .const (hpm n).integral_mem_Icc)
      (.const hh.integral_mem_Icc) (by simpa using hac)).sub
        ((hh.tendsto_integral_sq_sub hpm ha hlim).div_const 4))
    (tendsto_isingFieldFunctional_monotoneFieldFunctional hh (fun n => (hp n).1)
      (fun n => (hp n).2.1) hlim) fun n => ?_
  rw [← isingFieldFunctional_const_eq (hpm n).integral_mem_Icc.1]
  exact isingFieldFunctional_integral_sub_le (hp n).1 rfl

/-- **A lower bound of the entropy by a constant field.** For a monotone path `q` with the mean `c`
and every `r ≥ c`, `ℓ(r) + ½ r c + ¼ Var q ≤ S(q)`. The trial field is `q + (r - c)`. -/
theorem IsMonotonePath.field_const_add_variance_le_isingEntropy (hq : IsMonotonePath T q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) {r : ℝ} (hcr : c ≤ r) :
    ((monotoneFieldFunctional (fun _ => r) + r * c / 2 +
      (∫ u in (0 : ℝ)..1, (q u - c) ^ 2) / 4 : ℝ) : EReal) ≤ isingEntropy q := by
  have hh : IsMonotonePath (T + (r - c)) fun u => q u + (r - c) :=
    ⟨fun u hu w hw huw => add_le_add_left (hq.monotoneOn hu hw huw) _, fun u hu =>
      ⟨add_nonneg (hq.mem_Icc u hu).1 (sub_nonneg.2 hcr), add_le_add_left (hq.mem_Icc u hu).2 _⟩⟩
  have hm : ∫ u in (0 : ℝ)..1, (q u + (r - c)) = r := by
    rw [intervalIntegral.integral_add hq.intervalIntegrable intervalIntegrable_const, ← hc]
    simp
  have h1 := hh.monotoneFieldFunctional_integral_sub_le
  simp only [hm, show ∀ x : ℝ, x + (r - c) - r = x - c from fun x => by ring] at h1
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hq.le_isingEntropy hh)
  have h2 := hq.intervalIntegrable_sq_sub 0
  simp only [sub_zero] at h2
  have h3 : ∫ u in (0 : ℝ)..1, (q u + (r - c)) * q u =
      (∫ u in (0 : ℝ)..1, q u ^ 2) + (r - c) * c := by
    rw [hc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h2
      (hq.intervalIntegrable.const_mul _)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [h3]
  have h4 := hq.integral_sub_mean_sq hc
  linarith

/-- **The entropy of a path and of its mean:** `S(c) + ¼ ∫ (q - c)² ≤ S(q)`, where `c` is the mean
of the monotone path `q`. For `c ≥ 1` the right side is infinite. -/
theorem IsMonotonePath.isingEntropy_const_add_variance_le (hq : IsMonotonePath T q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) :
    isingEntropy (fun _ => c) + (((∫ u in (0 : ℝ)..1, (q u - c) ^ 2) / 4 : ℝ) : EReal) ≤
      isingEntropy q := by
  rcases le_or_gt 1 c with hc1 | hc1
  · exact le_top.trans_eq (isingEntropy_eq_top_of_one_le_integral (hc1.trans_eq hc)).symm
  have hc0 : 0 ≤ c := hc ▸ hq.integral_mem_Icc.1
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hc0, hc1⟩
  rw [isingEntropy_const_eq (hc0.trans hcr) hr, ← EReal.coe_add]
  exact hq.field_const_add_variance_le_isingEntropy hc hcr

/-- **The entropy exceeds a quarter of the second moment of the path:** for a monotone path `q` with
the mean `c`, `¼ ∫ q² + (𝔼 log cosh (√c G) - (c / 2 - c² / 4)) ≤ S(q)`. The second term is positive
for `c > 0`. The trial field is the path itself. -/
theorem IsMonotonePath.integral_sq_div_four_add_le_isingEntropy (hq : IsMonotonePath T q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) :
    (((∫ u in (0 : ℝ)..1, q u ^ 2) / 4 +
      (∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 - (c / 2 - c ^ 2 / 4)) : ℝ) : EReal) ≤
        isingEntropy q := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hq.le_isingEntropy hq)
  have h1 := hq.monotoneFieldFunctional_integral_sub_le
  have hc0 : 0 ≤ c := hc ▸ hq.integral_mem_Icc.1
  rw [← hc, hq.integral_sub_mean_sq hc, ← isingFieldFunctional_const_eq hc0,
    isingFieldFunctional_of_one_interval (isStepPath_const hc0)] at h1
  simp only [one_ne_zero, ite_false] at h1
  simp only [← sq]
  linarith

/-- **A lower bound of the entropy by the second moment of the path:** `¼ ∫ q² ≤ S(q)`. -/
theorem IsMonotonePath.integral_sq_div_four_le_isingEntropy (hq : IsMonotonePath T q) :
    (((∫ u in (0 : ℝ)..1, q u ^ 2) / 4 : ℝ) : EReal) ≤ isingEntropy q :=
  le_trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right (sub_nonneg.2
    (half_sub_sq_div_four_le_integral_log_cosh_sqrt hq.integral_mem_Icc.1))))
      (hq.integral_sq_div_four_add_le_isingEntropy rfl)

/-- **A lower bound of the entropy by the mean of the path:** `c² / 4 ≤ S(q)`. -/
theorem IsMonotonePath.sq_integral_div_four_le_isingEntropy (hq : IsMonotonePath T q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) : ((c ^ 2 / 4 : ℝ) : EReal) ≤ isingEntropy q := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hq.integral_sq_div_four_le_isingEntropy
  have h1 := hq.integral_sub_mean_sq hc
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  linarith

end MonotonePath

end SpinGlasses
