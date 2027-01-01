/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.HermiteCorrelation

/-!
# The mean of a product of two functions of correlated Gaussian variables

Let `Z` and `Z'` be centred Gaussian variables with the same variance and the covariance `c`. The
mean `E[f Z * f Z']` is a power series in `c` with nonnegative coefficients, the squares of the
Hermite coefficients of `f`. So it increases strictly on `c ≥ 0`, unless `f` is almost everywhere
constant, and a negative `c` gives at most the value of `|c|`.

## Main results

* `ProbabilityTheory.integral_mul_correlated_le_abs`,
  `ProbabilityTheory.strictMonoOn_integral_mul_correlated`: these facts for standard Gaussian
  variables and a square-integrable function.
* `ProbabilityTheory.integral_mul_multivariateGaussian_le_abs`,
  `ProbabilityTheory.strictMonoOn_integral_mul_multivariateGaussian`: the same for the bivariate
  Gaussian law with equal variances.

## References

* B. Loureiro, lecture notes on the statistical physics of supervised learning, Section 8 and
  Appendix A, for the Hermite expansion. The strict monotonicity is a consequence.
-/

public section

open MeasureTheory Real Set Polynomial
open scoped Nat

namespace ProbabilityTheory

/-- The Hermite expansion of `E[f Z * f Z']` for standard Gaussian variables with correlation `r`:
a power series in `r` with nonnegative coefficients. -/
private theorem hasSum_sq_integral_mul_correlated {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    {r : ℝ} (hr : |r| ≤ 1) :
    HasSum (fun n => r ^ n * ((∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) ^ 2 / n !))
      (∫ p, f p.1 * f (r * p.1 + √(1 - r ^ 2) * p.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h : r ^ 2 + √(1 - r ^ 2) ^ 2 = 1 := by
    rw [sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one r).2 hr))]
    ring
  convert hasSum_integral_mul_gaussianReal_correlated hf hf h using 2
  ring

/-- **A negative correlation gives a smaller value.** For standard Gaussian variables `Z`, `Z'` with
correlation `r` and a square-integrable function `f`, the mean `E[f Z * f Z']` is at most its value
for the correlation `|r|`. -/
theorem integral_mul_correlated_le_abs {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) {r : ℝ}
    (hr : |r| ≤ 1) :
    ∫ p, f p.1 * f (r * p.1 + √(1 - r ^ 2) * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
      ∫ p, f p.1 * f (|r| * p.1 + √(1 - |r| ^ 2) * p.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow r n))
    (by positivity)) (hasSum_sq_integral_mul_correlated hf hr)
    (hasSum_sq_integral_mul_correlated hf (by rwa [abs_abs]))

/-- **The mean `E[f Z * f Z']` increases strictly with the correlation** `r ∈ [0, 1]` of the
standard Gaussian variables `Z` and `Z'`, unless the square-integrable function `f` is almost
everywhere constant. -/
theorem strictMonoOn_integral_mul_correlated {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (hv : Var[f; gaussianReal 0 1] ≠ 0) :
    StrictMonoOn (fun r : ℝ => ∫ p, f p.1 * f (r * p.1 + √(1 - r ^ 2) * p.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) (Icc 0 1) := by
  obtain ⟨n, hn0, hn⟩ : ∃ n ≠ 0, ∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1 ≠ 0 := by
    by_contra! h
    refine hv ?_
    have h1 := hasSum_sq_integral_mul_correlated hf (r := 1) (by simp)
    have h2 := h1.unique (hasSum_single 0 fun n hn => by simp [h n hn])
    simp only [one_pow, sub_self, sqrt_zero, zero_mul, add_zero, one_mul, hermite_zero, map_one,
      Nat.factorial_zero, Nat.cast_one, div_one] at h2
    rw [integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun z => f z * f z)] at h2
    rw [variance_eq_sub hf]
    simpa [sq, sub_eq_zero] using h2
  intro r hr s hs hrs
  have hr1 : |r| ≤ 1 := (abs_of_nonneg hr.1).trans_le hr.2
  have hs1 : |s| ≤ 1 := (abs_of_nonneg hs.1).trans_le hs.2
  refine hasSum_lt (i := n) (fun m => ?_) ?_ (hasSum_sq_integral_mul_correlated hf hr1)
    (hasSum_sq_integral_mul_correlated hf hs1)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hrs.le m) (by positivity)
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hrs hr.1 hn0) (by positivity)

/-- Two centred Gaussian variables with the same variance `ρ` in terms of two independent standard
Gaussian variables. -/
theorem integral_mul_multivariateGaussian_eq_correlated {k : ℝ → ℝ} (hk : Measurable k) {ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hr : |r| ≤ 1) :
    ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![ρ, ρ * r; ρ * r, ρ] =
      ∫ p, k (√ρ * p.1) * k (√ρ * (r * p.1 + √(1 - r ^ 2) * p.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have h1 := sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one r).2 hr))
  have h2 := sq_sqrt hρ
  set a : Fin 2 → Fin 2 → ℝ := ![![√ρ, 0], ![√ρ * r, √ρ * √(1 - r ^ 2)]] with ha
  have hS : (!![ρ, ρ * r; ρ * r, ρ] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => a i ⬝ᵥ a j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, dotProduct, Fin.sum_univ_two] <;> grind
  have hm : Measurable fun ξ : Fin 2 → ℝ => WithLp.toLp 2 fun i => a i ⬝ᵥ ξ :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => by
      simp only [dotProduct]
      fun_prop)
  have hF : Measurable fun x : EuclideanSpace ℝ (Fin 2) => k (x 0) * k (x 1) :=
    (hk.comp (PiLp.continuous_apply 2 _ 0).measurable).mul
      (hk.comp (PiLp.continuous_apply 2 _ 1).measurable)
  rw [hS, ← map_toLp_dotProduct_pi_gaussianReal,
    integral_map hm.aemeasurable hF.aestronglyMeasurable,
    ← ((measurePreserving_finTwoArrow (gaussianReal 0 1)).symm _).integral_comp'
      (g := fun ξ : Fin 2 → ℝ => k (a 0 ⬝ᵥ ξ) * k (a 1 ⬝ᵥ ξ))]
  simp [ha, dotProduct, Fin.sum_univ_two, mul_add, mul_assoc]
/-- The map `z ↦ √ρ * z` takes the standard Gaussian law to the centred one of variance `ρ`. -/
private theorem measurePreserving_sqrt_mul {ρ : ℝ} :
    MeasurePreserving (fun z : ℝ => √ρ * z) (gaussianReal 0 1) (gaussianReal 0 ρ.toNNReal) :=
  have h : √(ρ.toNNReal : ℝ) = √ρ := by rw [Real.sqrt, Real.sqrt, toNNReal_coe]
  ⟨by fun_prop, by rw [gaussianReal_zero_eq_map_sqrt_mul ρ.toNNReal, h]⟩

/-- The bivariate mean as a function of the correlation `c / ρ`. -/
private theorem integral_mul_multivariateGaussian_eq_div {k : ℝ → ℝ} (hk : Measurable k) {ρ c : ℝ}
    (hρ : 0 < ρ) (hc : |c| ≤ ρ) :
    ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![ρ, c; c, ρ] =
      ∫ p, k (√ρ * p.1) * k (√ρ * (c / ρ * p.1 + √(1 - (c / ρ) ^ 2) * p.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [← integral_mul_multivariateGaussian_eq_correlated hk hρ.le
    (by rwa [abs_div, abs_of_pos hρ, div_le_one hρ]), mul_div_cancel₀ _ hρ.ne']

/-- **A negative covariance gives a smaller value.** Here both variables have the variance `ρ`. -/
theorem integral_mul_multivariateGaussian_le_abs {k : ℝ → ℝ} (hk : Measurable k) {ρ : ℝ}
    (hk2 : MemLp k 2 (gaussianReal 0 ρ.toNNReal)) {c : ℝ} (hc : |c| ≤ ρ) :
    ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![ρ, c; c, ρ] ≤
      ∫ x, k (x 0) * k (x 1)
        ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![ρ, |c|; |c|, ρ] := by
  rcases ((abs_nonneg c).trans hc).eq_or_lt with rfl | hρ
  · rw [abs_nonpos_iff.1 hc, abs_zero]
  have h := integral_mul_correlated_le_abs
    (hk2.comp_measurePreserving measurePreserving_sqrt_mul) (r := c / ρ)
    (by rwa [abs_div, abs_of_pos hρ, div_le_one hρ])
  rw [integral_mul_multivariateGaussian_eq_div hk hρ hc,
    integral_mul_multivariateGaussian_eq_div hk hρ (by rwa [abs_abs])]
  simpa only [Function.comp_apply, abs_div, abs_of_pos hρ] using h

/-- **The mean `E[k Z * k Z']` increases strictly with the covariance** `c ∈ [0, ρ]` of centred
Gaussian variables `Z` and `Z'` of variance `ρ`, unless `k` is almost everywhere constant. -/
theorem strictMonoOn_integral_mul_multivariateGaussian {k : ℝ → ℝ} (hk : Measurable k) {ρ : ℝ}
    (hk2 : MemLp k 2 (gaussianReal 0 ρ.toNNReal)) (hv : Var[k; gaussianReal 0 ρ.toNNReal] ≠ 0) :
    StrictMonoOn (fun c : ℝ => ∫ x, k (x 0) * k (x 1)
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![ρ, c; c, ρ]) (Icc 0 ρ) := by
  intro c hc d hd hcd
  have hρ : 0 < ρ := (hc.1.trans_lt hcd).trans_le hd.2
  have hT := measurePreserving_sqrt_mul (ρ := ρ)
  have h := strictMonoOn_integral_mul_correlated (hk2.comp_measurePreserving hT)
    (by rwa [Function.comp_def, hT.variance_fun_comp hk.aemeasurable])
    ⟨div_nonneg hc.1 hρ.le, (div_le_one hρ).2 hc.2⟩ ⟨div_nonneg hd.1 hρ.le, (div_le_one hρ).2 hd.2⟩
    (div_lt_div_of_pos_right hcd hρ)
  beta_reduce
  rw [integral_mul_multivariateGaussian_eq_div hk hρ ((abs_of_nonneg hc.1).trans_le hc.2),
    integral_mul_multivariateGaussian_eq_div hk hρ ((abs_of_nonneg hd.1).trans_le hd.2)]
  exact h

end ProbabilityTheory
