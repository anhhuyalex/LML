/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.HermiteCorrelation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardPair
import TauCeti.Probability.Distributions.Gaussian.Symmetry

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
* `ProbabilityTheory.integral_mul_correlated_neg_lt`,
  `ProbabilityTheory.integral_mul_multivariateGaussian_neg_lt`: the value at `-c` is strictly
  smaller than the value at `c > 0`, unless `f` is almost everywhere even.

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

/-- **A negative correlation gives a strictly smaller value.** For standard Gaussian variables `Z`,
`Z'` with correlation `r ∈ (0, 1]` and a square-integrable function `f` that is not almost
everywhere even, the mean `E[f Z * f Z']` is larger than for the correlation `-r`. -/
theorem integral_mul_correlated_neg_lt {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (hv : ¬ f =ᵐ[gaussianReal 0 1] fun z => f (-z)) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    ∫ p, f p.1 * f (-r * p.1 + √(1 - (-r) ^ 2) * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) <
      ∫ p, f p.1 * f (r * p.1 + √(1 - r ^ 2) * p.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hr1 : |r| ≤ 1 := (abs_of_nonneg hr.1.le).trans_le hr.2
  obtain ⟨n, hno, hn⟩ : ∃ n, Odd n ∧ ∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1 ≠ 0 := by
    by_contra! h
    refine hv ?_
    -- otherwise the correlations `1` and `-1` give the same value
    have h1 := (hasSum_sq_integral_mul_correlated hf (r := -1) (by simp)).unique
      ((hasSum_sq_integral_mul_correlated hf (r := 1) (by simp)).congr_fun fun n => by
        rcases n.even_or_odd with he | ho
        · rw [he.neg_one_pow, one_pow]
        · rw [h n ho]
          simp)
    simp only [even_two.neg_pow, one_pow, sub_self, sqrt_zero, zero_mul, add_zero, one_mul,
      neg_mul] at h1
    rw [integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun z => f z * f (-z)),
      integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun z => f z * f z)] at h1
    simp only [probReal_univ, one_smul] at h1
    have hN : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
      Measure.measurePreserving_neg _
    have hf' : MemLp (fun z => f (-z)) 2 (gaussianReal 0 1) := hf.comp_measurePreserving hN
    have h2 : ∫ z, f (-z) * f (-z) ∂gaussianReal 0 1 = ∫ z, f z * f z ∂gaussianReal 0 1 :=
      integral_neg_eq_self (fun z => f z * f z) _
    have h3 : ∫ z, (f z - f (-z)) ^ 2 ∂gaussianReal 0 1 = 0 := by
      have e (z : ℝ) : (f z - f (-z)) ^ 2 = f z * f z + f (-z) * f (-z) - 2 * (f z * f (-z)) := by
        ring
      simp only [e]
      have i1 : Integrable (fun z => f z * f z) (gaussianReal 0 1) := hf.integrable_mul hf
      have i2 : Integrable (fun z => f (-z) * f (-z)) (gaussianReal 0 1) := hf'.integrable_mul hf'
      have i3 : Integrable (fun z => f z * f (-z)) (gaussianReal 0 1) := hf.integrable_mul hf'
      rw [integral_sub (i1.fun_add i2) (i3.const_mul 2), integral_add i1 i2]
      rw [integral_const_mul, h1, h2]
      ring
    have h4 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
      (hf.sub hf').integrable_sq).1 h3
    exact h4.mono fun z hz => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)
  refine hasSum_lt (i := n) (fun m => ?_) ?_
    (hasSum_sq_integral_mul_correlated hf (r := -r) (by rwa [abs_neg]))
    (hasSum_sq_integral_mul_correlated hf hr1)
  · refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq ?_) (by positivity)
    rw [abs_pow, abs_neg, abs_of_pos hr.1]
  · refine mul_lt_mul_of_pos_right ?_ (by positivity)
    rw [hno.neg_pow]
    exact neg_lt_self (pow_pos hr.1 n)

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
  have hF : Measurable fun y : ℝ × ℝ => k y.1 * k y.2 := by fun_prop
  have h := map_multivariateGaussian_fin_two_eq √ρ √ρ (r := c / ρ)
    (by rwa [abs_div, abs_of_pos hρ, div_le_one hρ])
  rw [sq_sqrt hρ.le, mul_self_sqrt hρ.le, mul_div_cancel₀ _ hρ.ne'] at h
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1) := by fun_prop
  refine (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm.trans ?_
  rw [h, integral_map (by fun_prop) hF.aestronglyMeasurable]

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

/-- **The mean `E[k Z * k Z']` is smaller for the covariance `-c` than for `c`**, if `Z`, `Z'` are
centred Gaussian variables of variance `ρ`, `c ∈ (0, ρ]`, and `k` is not almost everywhere even. -/
theorem integral_mul_multivariateGaussian_neg_lt {k : ℝ → ℝ} (hk : Measurable k) {ρ : ℝ}
    (hk2 : MemLp k 2 (gaussianReal 0 ρ.toNNReal))
    (hv : ¬ k =ᵐ[gaussianReal 0 ρ.toNNReal] fun z => k (-z)) {c : ℝ} (hc : c ∈ Ioc 0 ρ) :
    ∫ x, k (x 0) * k (x 1)
        ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![ρ, -c; -c, ρ] <
      ∫ x, k (x 0) * k (x 1)
        ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![ρ, c; c, ρ] := by
  have hρ : 0 < ρ := hc.1.trans_le hc.2
  have hc' : |c| ≤ ρ := (abs_of_pos hc.1).trans_le hc.2
  have hT := measurePreserving_sqrt_mul (ρ := ρ)
  have h := integral_mul_correlated_neg_lt (hk2.comp_measurePreserving hT) (r := c / ρ)
    (fun h => hv ?_) ⟨div_pos hc.1 hρ, (div_le_one hρ).2 hc.2⟩
  · rw [integral_mul_multivariateGaussian_eq_div hk hρ hc',
      integral_mul_multivariateGaussian_eq_div hk hρ (by rwa [abs_neg]), neg_div]
    exact h
  · rw [← hT.map_eq]
    refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun hk (by fun_prop))).2 ?_
    exact h.mono fun z hz => by simpa only [Function.comp_apply, mul_neg] using hz

end ProbabilityTheory
