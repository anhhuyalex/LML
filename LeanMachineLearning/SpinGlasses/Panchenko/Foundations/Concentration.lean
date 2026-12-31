/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.MixedPSpin
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
import LeanMachineLearning.SpinGlasses.Basic
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Concentration of the free energy

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Real NNReal

namespace SpinGlasses

section MixedPSpin

variable {ι : Type*} [Fintype ι] [Nonempty ι] {β : ℕ → ℝ} {S : Type*} (v : S → ι → ℝ)
  (H : (∀ p : ℕ, (Fin p → ι) → ℝ) → S → ℝ)
  (hH : ∀ g s, H g s = ∑' p, β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
    ∑ idx, g p idx * ∏ k, v s (idx k)))
  (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|)

include hH hβ0 hβ

/-- The variance of the mixed Hamiltonian at a configuration with `‖v s‖² ≤ N` is at most `N ξ(1)`,
`ξ(1) = ∑ₚ β_p²`. -/
theorem integral_mixedPSpin_sq_le {s : S} (hs : v s ⬝ᵥ v s ≤ Fintype.card ι) :
    ∫ g, H g s ^ 2 ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι =>
      gaussianReal 0 1) ≤ Fintype.card ι * ∑' p, β p ^ 2 := by
  have hR := abs_inv_mul_dotProduct_le_one_of_dotProduct_self_le _ _ hs hs
  simp only [sq (H _ s), integral_mixedPSpin_mul_mixedPSpin v H hH hβ0 hβ hs hs]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (summable_mul_pow_of_mem_Icc (hβ.of_abs.pow two_pos).abs (abs_le.1 hR) id).tsum_le_tsum
    (fun p => ?_) (hβ.of_abs.pow two_pos)
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((le_abs_self _).trans ((abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) hR)))

/-- The variance of the mixed Hamiltonian at a configuration with `‖v s‖² = N`, in particular at a
point of the hypercube, is `N ξ(1)`, `ξ(1) = ∑ₚ β_p²`: the self-overlap is `1`. -/
theorem integral_mixedPSpin_sq {s : S} (hs : v s ⬝ᵥ v s = Fintype.card ι) :
    ∫ g, H g s ^ 2 ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι =>
      gaussianReal 0 1) = Fintype.card ι * ∑' p, β p ^ 2 := by
  simp only [sq (H _ s), integral_mixedPSpin_mul_mixedPSpin v H hH hβ0 hβ hs.le hs.le, hs,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0), one_pow,
    mul_one]

variable [Fintype S] [Nonempty S] (hv : ∀ s, v s ⬝ᵥ v s ≤ Fintype.card ι)

include hv

/-- **The free energy of the mixed `p`-spin model is sub-Gaussian**: `X_N - 𝔼 X_N` with
`X_N = N⁻¹ log Z_N`, `Z_N = ∑_s exp (H_N(s))`, is sub-Gaussian with parameter `2 ξ(1) / N`,
`ξ(1) = ∑ₚ β_p²`.  This is `hasSubgaussianMGF_log_sum_exp` rescaled by `N⁻¹`
(`HasSubgaussianMGF.const_mul`). -/
theorem mixedPSpin_free_energy_hasSubgaussianMGF :
    HasSubgaussianMGF
      (fun g => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ s, Real.exp (H g s)) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ g', Real.log (∑ s, Real.exp (H g' s))
          ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1))
      (2 * (∑' p, β p ^ 2) / Fintype.card ι).toNNReal
      (Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hξ : 0 ≤ ∑' p, β p ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ 2 * (∑' p, β p ^ 2) / Fintype.card ι := by positivity
  have key := (hasSubgaussianMGF_log_sum_exp (mixedPSpin_hasGaussianLaw v H hH hβ0 hβ hv)
    (v := Fintype.card ι * ∑' p, β p ^ 2)
    (fun s => integral_mixedPSpin_sq_le v H hH hβ0 hβ (hv s)) (fun _ => 0)).const_mul
    (Fintype.card ι : ℝ)⁻¹
  simp only [add_zero] at key
  convert key using 1
  · ext g
    ring
  · refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ hc]
    change _ = ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
      (2 * ((Fintype.card ι * ∑' p, β p ^ 2).toNNReal : ℝ))
    rw [Real.coe_toNNReal _ (mul_nonneg hN.le hξ)]
    field_simp

/-- **Concentration of the free energy of the mixed `p`-spin model**
([Panchenko, 2013, Eq. (1.42)]): for `X_N = N⁻¹ log Z_N`, `Z_N = ∑_s exp (H_N(s))`,
`ℙ(|X_N - 𝔼 X_N| ≥ x) ≤ 2 exp (-N x² / (4 ξ(1)))`, `ξ(1) = ∑ₚ β_p²`. -/
theorem mixedPSpin_free_energy_concentration {x : ℝ} (hx : 0 ≤ x) :
    (Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1).real
      {g | x ≤ |(Fintype.card ι : ℝ)⁻¹ * Real.log (∑ s, Real.exp (H g s)) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ g', Real.log (∑ s, Real.exp (H g' s))
          ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1)|} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) * x ^ 2 / (4 * ∑' p, β p ^ 2)) := by
  have hc : 0 ≤ 2 * (∑' p, β p ^ 2) / Fintype.card ι := by positivity
  refine ((mixedPSpin_free_energy_hasSubgaussianMGF v H hH hβ0 hβ hv).measureReal_abs_ge_le
    hx).trans_eq ?_
  rw [Real.coe_toNNReal _ hc]
  rcases eq_or_ne (∑' p, β p ^ 2) 0 with h0 | h0
  · simp [h0]
  · congr 2
    field_simp
    ring

/-- **Variance of the free energy of the mixed `p`-spin model:** `𝔼 (X_N - 𝔼 X_N)² ≤ ξ(1) / N`
(the book has the constant `8`). The constant `1` comes from the Gaussian Poincaré inequality
(`variance_log_sum_exp_le_of_hasGaussianLaw`). -/
theorem mixedPSpin_free_energy_variance_le :
    ∫ g, ((Fintype.card ι : ℝ)⁻¹ * Real.log (∑ s, Real.exp (H g s)) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ g', Real.log (∑ s, Real.exp (H g' s))
          ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1)) ^ 2
      ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1) ≤
      (∑' p, β p ^ 2) / Fintype.card ι := by
  refine (integral_sq_mul_log_sum_exp_sub_le (mixedPSpin_hasGaussianLaw v H hH hβ0 hβ hv)
    (fun s => integral_mixedPSpin_sq_le v H hH hβ0 hβ (hv s)) _).trans_eq ?_
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

end MixedPSpin

end SpinGlasses
