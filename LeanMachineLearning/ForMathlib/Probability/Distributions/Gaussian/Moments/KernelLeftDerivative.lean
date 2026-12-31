/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.PowerSeriesLeftDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.HermiteCorrelation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.LocallyLipschitz
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.Calculus.Rademacher

/-!
# The left derivative of a Gaussian kernel at correlation `1`

For `f ∈ L² (γ)` let `K q = E f (Z) f (q Z + √(1 - q²) W)` with `Z, W` independent standard
Gaussians, and `cₙ = E [He_n (Z) f (Z)]`. As `q` increases to `1`,
`(K 1 - K q) / (1 - q) → ∑ n cₙ² / n!`, a value in `[0, ∞]`. So the left derivative of the kernel
at `1` is finite exactly when `∑ n cₙ² / n! < ∞`, the Hermite form of the Gaussian Sobolev
condition.

## Main results

* `ProbabilityTheory.tendsto_ofReal_gaussianKernel_leftDerivative`.
* `ProbabilityTheory.integral_hermite_succ_mul_gaussianReal_of_primitive`:
  `E [He_{n+1} f] = E [He_n g]` for a primitive `f` of `g ∈ L²`.
* `ProbabilityTheory.integral_hermite_succ_mul_gaussianReal`: the locally Lipschitz case.
* `ProbabilityTheory.tendsto_ofReal_gaussianKernel_leftDerivative_deriv`: for locally Lipschitz `f`
  with `f, f' ∈ L²` the left derivative is `E f' (Z)²`.

## References

* J. Zavatone-Veth and C. Pehlevan, *Activation function dependence of the storage capacity of
  treelike neural networks*, Physical Review E 103 (2021); quoted in J. Zavatone-Veth's PhD thesis
  (Harvard, 2024), Section 6.2.
-/

public section

open Filter MeasureTheory Polynomial
open scoped Topology Nat

namespace ProbabilityTheory

/-- **Parseval's identity** for the probabilists' Hermite coefficients. -/
theorem hasSum_sq_integral_hermite_mul_gaussianReal {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) :
    HasSum (fun n : ℕ => (∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) ^ 2 / n !)
      (∫ z, f z ^ 2 ∂gaussianReal 0 1) := by
  have h := hasSum_integral_mul_gaussianReal_correlated hf hf (ρ := 1) (σ := 0) (by norm_num)
  simp only [one_pow, one_mul, zero_mul, add_zero] at h
  rw [integral_fun_fst (fun z => f z * f z), probReal_univ, one_smul] at h
  simpa only [pow_two] using h

/-- **The left derivative of the Gaussian kernel at `1`** (thesis (6.4) and Section 6.2). -/
theorem tendsto_ofReal_gaussianKernel_leftDerivative {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) :
    Tendsto (fun q => ENNReal.ofReal ((∫ z, f z ^ 2 ∂gaussianReal 0 1 -
        ∫ p, f p.1 * f (q * p.1 + √(1 - q ^ 2) * p.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) / (1 - q)))
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, ENNReal.ofReal
        (n * ((∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) ^ 2 / n !)))) := by
  set a : ℕ → ℝ := fun n =>
    (∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) ^ 2 / n ! with ha
  have ha0 (n : ℕ) : 0 ≤ a n := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have key {q σ : ℝ} (h : q ^ 2 + σ ^ 2 = 1) : HasSum (fun n => a n * q ^ n)
      (∫ p, f p.1 * f (q * p.1 + σ * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (hasSum_integral_mul_gaussianReal_correlated hf hf h).congr_fun fun n => by
      simp only [ha]
      ring
  have h1 : HasSum a (∫ z, f z ^ 2 ∂gaussianReal 0 1) :=
    hasSum_sq_integral_hermite_mul_gaussianReal hf
  refine (ENNReal.tendsto_ofReal_tsum_sub_tsum_mul_pow_div ha0 h1.summable).congr' ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with q hq
  have hσ : q ^ 2 + √(1 - q ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ hq.1 hq.2.le))]
    ring
  rw [h1.tsum_eq, (key hσ).tsum_eq]

/-- Gaussian integration by parts raises the degree of a Hermite coefficient:
`E [He_{n+1} (Z) f (Z)] = E [He_n (Z) g (Z)]` for `f = c + ∫₀ g` with `g ∈ L²`. -/
theorem integral_hermite_succ_mul_gaussianReal_of_primitive {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1)) (c : ℝ) (n : ℕ) :
    ∫ z, aeval z (hermite (n + 1)) * (c + ∫ t in 0..z, g t) ∂gaussianReal 0 1 =
      ∫ z, aeval z (hermite n) * g z ∂gaussianReal 0 1 := by
  have hP (p : ℤ[X]) : MemLp (fun z : ℝ => aeval z p) 2 (gaussianReal 0 1) := by
    simpa only [eval_map_algebraMap] using TauCeti.memLp_eval_gaussianReal 0 1
      (p.map (algebraMap ℤ ℝ)) (p := 2) ENNReal.ofNat_ne_top
  set f := fun z => c + ∫ t in 0..z, g t with hf
  have hf2 : MemLp f 2 (gaussianReal 0 1) :=
    memLp_two_add_intervalIntegral_gaussianReal one_ne_zero hg c
  have hgl := locallyIntegrable_of_integrable_gaussianReal one_ne_zero (hg.integrable one_le_two)
  have hXP (z : ℝ) : z * (f z * aeval z (hermite n)) = aeval z (X * hermite n) * f z := by
    rw [map_mul, aeval_X]
    ring
  have hQ (z : ℝ) := (hermite n).hasDerivAt_aeval z
  have hQ' : Continuous fun z : ℝ => aeval z (derivative (hermite n)) :=
    (derivative (hermite n)).continuous_aeval
  have hfp (z : ℝ) : f z = f 0 + ∫ t in 0..z, g t := by
    simp only [hf, intervalIntegral.integral_same, add_zero]
  have hF := mul_eq_add_intervalIntegral_of_primitive hgl hfp hQ hQ'
  have h1 : Integrable (fun z => f z * aeval z (derivative (hermite n))) (gaussianReal 0 1) :=
    hf2.integrable_mul (hP _)
  have h2 : Integrable (fun z => g z * aeval z (hermite n)) (gaussianReal 0 1) :=
    hg.integrable_mul (hP _)
  have h3 : Integrable (fun z => aeval z (X * hermite n) * f z) (gaussianReal 0 1) :=
    (hP _).integrable_mul hf2
  have hG := h2.add h1
  have h := integral_id_mul_gaussianReal_of_primitive (v := 1)
    (locallyIntegrable_of_integrable_gaussianReal one_ne_zero hG) hF
    (by simpa only [hXP] using h3) (hf2.integrable_mul (hP _)) hG
  simp only [Pi.add_apply, hXP] at h
  rw [integral_add h2 h1, NNReal.coe_one, one_mul] at h
  have h1' : Integrable (fun z => aeval z (derivative (hermite n)) * f z) (gaussianReal 0 1) :=
    (hP _).integrable_mul hf2
  simp only [hermite_succ, map_sub, sub_mul]
  rw [integral_sub h3 h1', h]
  simp only [mul_comm, add_sub_cancel_right]

/-- Gaussian integration by parts raises the degree of a Hermite coefficient:
`E [He_{n+1} (Z) f (Z)] = E [He_n (Z) f' (Z)]` for locally Lipschitz `f`. -/
theorem integral_hermite_succ_mul_gaussianReal {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (hdf : MemLp (deriv f) 2 (gaussianReal 0 1)) (n : ℕ) :
    ∫ z, aeval z (hermite (n + 1)) * f z ∂gaussianReal 0 1 =
      ∫ z, aeval z (hermite n) * deriv f z ∂gaussianReal 0 1 := by
  rw [← integral_hermite_succ_mul_gaussianReal_of_primitive hdf (f 0)]
  simp only [hf.intervalIntegral_deriv, add_sub_cancel]

/-- **The left derivative of the Gaussian kernel at `1` is `E f' (Z)²`** for a locally Lipschitz
activation with `f, f' ∈ L²`. -/
theorem tendsto_ofReal_gaussianKernel_leftDerivative_deriv {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (hf2 : MemLp f 2 (gaussianReal 0 1)) (hdf : MemLp (deriv f) 2 (gaussianReal 0 1)) :
    Tendsto (fun q => ENNReal.ofReal ((∫ z, f z ^ 2 ∂gaussianReal 0 1 -
        ∫ p, f p.1 * f (q * p.1 + √(1 - q ^ 2) * p.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) / (1 - q)))
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal (∫ z, deriv f z ^ 2 ∂gaussianReal 0 1))) := by
  have h := tendsto_ofReal_gaussianKernel_leftDerivative hf2
  have hP := hasSum_sq_integral_hermite_mul_gaussianReal hdf
  have hb (n : ℕ) : (0 : ℝ) ≤
      (∫ z, aeval z (hermite n) * deriv f z ∂gaussianReal 0 1) ^ 2 / n ! :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  convert h using 2
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← hP.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hb hP.summable]
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, zero_add]
  refine tsum_congr fun n => congrArg _ ?_
  rw [integral_hermite_succ_mul_gaussianReal hf hdf, Nat.factorial_succ]
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  push_cast
  field_simp

end ProbabilityTheory
