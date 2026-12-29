/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianClassRecurrence
import LeanMachineLearning.ForMathlib.Probability.Moments.SmallDenominator
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# Lower bounds for Lebesgue integrals of exponentials by Gaussian averages

Let `ν` be the law of `g / √s` for a standard Gaussian `g` of a finite-dimensional real inner
product space `E` of dimension `d`.

* `ProbabilityTheory.exp_integral_le_mul_integral_exp_of_le_add_sq_norm`: if
  `P v ≤ ψ (z₀ + v) + s ‖v‖² / 2`, then `exp (∫ P dν) ≤ (s / 2 π) ^ (d / 2) ∫ exp ψ`. This is
  Jensen's inequality for `ν`, written for the Lebesgue integral.
* `ProbabilityTheory.integrable_and_integral_quartic_map_inv_sqrt_smul_stdGaussian`: the `ν`-mean
  of a polynomial of degree four in the variables `⟪x i, v⟫` without mixed terms.
-/

@[expose] public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lower bound for `∫ exp ψ` by a Gaussian average.** Let `ν` be the law of `g / √s`, `s > 0`,
for a standard Gaussian `g` of `E`. If `exp ψ` is Lebesgue integrable, `P` is `ν`-integrable and
`P v ≤ ψ (z₀ + v) + s ‖v‖² / 2` for every `v`, then
`exp (∫ P dν) ≤ (s / (2 π)) ^ (d / 2) ∫ exp ψ` with `d = dim E`. -/
theorem exp_integral_le_mul_integral_exp_of_le_add_sq_norm {s : ℝ} (hs : 0 < s) {ψ P : E → ℝ}
    (z₀ : E) (hψ : Integrable fun z => Real.exp (ψ z))
    (hP : Integrable P ((stdGaussian E).map fun g => (√s)⁻¹ • g))
    (hle : ∀ v, P v ≤ ψ (z₀ + v) + s / 2 * ‖v‖ ^ 2) :
    Real.exp (∫ v, P v ∂(stdGaussian E).map fun g => (√s)⁻¹ • g) ≤
      (s / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * ∫ z, Real.exp (ψ z) := by
  have he : ∀ z : E, Real.exp (-(s * ‖z‖ ^ 2 / 2)) * Real.exp (ψ (z₀ + z) + s / 2 * ‖z‖ ^ 2) =
      Real.exp (ψ (z₀ + z)) := fun z => by
    rw [← Real.exp_add]; congr 1; ring
  have hJ := exp_neg_integral_le_integral_exp (B := fun v => -P v) hP.neg
    (integrable_map_inv_sqrt_smul_stdGaussian_of_integrable_smul hs
      ((hψ.comp_add_left z₀).congr (ae_of_all _ fun z => (he z).symm)))
    fun v => by simpa using hle v
  rw [integral_neg, neg_neg] at hJ
  refine hJ.trans_eq ?_
  rw [integral_map_inv_sqrt_smul_stdGaussian hs]
  simp_rw [he]
  rw [integral_add_left_eq_self (μ := volume) (fun z => Real.exp (ψ z)) z₀]

/-- **The `ν`-mean of a sum of powers of marginals:** for `ν` the law of `g / √s`, the function
`∑ i, c i ⟪x i, v⟫ ^ k` is `ν`-integrable, with mean `(√s)⁻¹ ^ k E y ^ k ∑ i, c i ‖x i‖ ^ k` for
`y ∼ N(0, 1)`. -/
theorem integrable_and_integral_sum_inner_pow_map_inv_sqrt_smul_stdGaussian {ι : Type*}
    [Fintype ι] (s : ℝ) (x : ι → E) (c : ι → ℝ) (k : ℕ) :
    Integrable (fun v => ∑ i, c i * ⟪x i, v⟫ ^ k) ((stdGaussian E).map fun g => (√s)⁻¹ • g) ∧
      ∫ v, ∑ i, c i * ⟪x i, v⟫ ^ k ∂(stdGaussian E).map (fun g => (√s)⁻¹ • g) =
        (√s)⁻¹ ^ k * (∫ y : ℝ, y ^ k ∂gaussianReal 0 1) * ∑ i, c i * ‖x i‖ ^ k := by
  have hi := fun i => (integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s (x i) k).const_mul (c i)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_inner_pow_map_inv_sqrt_smul_stdGaussian, mul_pow]
  ring

/-- **The mean of a quartic polynomial without mixed terms:** let `ν` be the law of `g / √s`,
`s > 0`. The polynomial
`c + ⟪w, v⟫ + ∑ a i ⟪x i, v⟫² + b ‖v‖² + ∑ t i ⟪x i, v⟫³ + ∑ f i ⟪x i, v⟫⁴` is `ν`-integrable, with
mean `c + (∑ a i ‖x i‖² + b d) / s + 3 (∑ f i ‖x i‖⁴) / s²`, `d = dim E`. -/
theorem integrable_and_integral_quartic_map_inv_sqrt_smul_stdGaussian {ι : Type*} [Fintype ι]
    {s : ℝ} (hs : 0 < s) (x : ι → E) (w : E) (c b : ℝ) (a t f : ι → ℝ) :
    Integrable (fun v => c + ⟪w, v⟫ + ∑ i, a i * ⟪x i, v⟫ ^ 2 + b * ‖v‖ ^ 2 +
        ∑ i, t i * ⟪x i, v⟫ ^ 3 + ∑ i, f i * ⟪x i, v⟫ ^ 4)
        ((stdGaussian E).map fun g => (√s)⁻¹ • g) ∧
      ∫ v, (c + ⟪w, v⟫ + ∑ i, a i * ⟪x i, v⟫ ^ 2 + b * ‖v‖ ^ 2 + ∑ i, t i * ⟪x i, v⟫ ^ 3 +
          ∑ i, f i * ⟪x i, v⟫ ^ 4) ∂(stdGaussian E).map (fun g => (√s)⁻¹ • g) =
        c + (∑ i, a i * ‖x i‖ ^ 2 + b * finrank ℝ E) / s +
          3 * (∑ i, f i * ‖x i‖ ^ 4) / s ^ 2 := by
  have h3 : ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa using integral_pow_scaled_gaussianReal_of_odd 1 (m := 3) (by decide)
  have hs2 : (√s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have hs4 : (√s)⁻¹ ^ 4 = (s ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2, inv_pow]
  set ν : Measure E := (stdGaussian E).map fun g => (√s)⁻¹ • g
  have hadd {p q : E → ℝ} {y z : ℝ} (hp : Integrable p ν ∧ ∫ v, p v ∂ν = y)
      (hq : Integrable q ν ∧ ∫ v, q v ∂ν = z) :
      Integrable (fun v => p v + q v) ν ∧ ∫ v, (p v + q v) ∂ν = y + z :=
    ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2]⟩
  have hc : Integrable (fun _ : E => c) ν ∧ ∫ _ : E, c ∂ν = c := ⟨integrable_const c, by simp⟩
  have hw : Integrable (fun v => ⟪w, v⟫) ν ∧ ∫ v, ⟪w, v⟫ ∂ν = 0 :=
    ⟨by simpa using integrable_inner_pow_map_inv_sqrt_smul_stdGaussian s w 1,
      by simpa using integral_inner_pow_map_inv_sqrt_smul_stdGaussian s w 1⟩
  have hn : Integrable (fun v : E => b * ‖v‖ ^ 2) ν ∧
      ∫ v, b * ‖v‖ ^ 2 ∂ν = b * ((finrank ℝ E : ℝ) / s) :=
    ⟨(integrable_norm_sq_map_inv_sqrt_smul_stdGaussian s).const_mul b, by
      rw [integral_const_mul, integral_norm_sq_map_inv_sqrt_smul_stdGaussian hs]⟩
  have hk := integrable_and_integral_sum_inner_pow_map_inv_sqrt_smul_stdGaussian s x
  obtain ⟨hi, he⟩ := hadd (hadd (hadd (hadd (hadd hc hw) (hk a 2)) hn) (hk t 3)) (hk f 4)
  refine ⟨hi, he.trans ?_⟩
  simp only [h3, hs2, hs4, integral_sq_gaussianReal_zero_one,
    integral_pow_four_gaussianReal_zero_one]
  ring

end ProbabilityTheory
