/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianVector
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianComparison
public import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.MixedPSpin
public import LeanMachineLearning.SpinGlasses.Gaussian.LogSumExpConcentration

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

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {β : ℕ → ℝ}
  (H : (∀ p : ℕ, (Fin p → ι) → ℝ) → (ι → ℤˣ) → ℝ)
  (hH : ∀ g σ, H g σ = ∑' p, β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
    ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ)))
  (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|)

include hH hβ0 hβ

omit [DecidableEq ι] in
/-- The variance of the mixed Hamiltonian at a hypercube point is `N ξ(1)`, `ξ(1) = ∑ₚ β_p²`: the
self-overlap is `1`. -/
theorem integral_mixedPSpin_sq (σ : ι → ℤˣ) :
    ∫ g, H g σ ^ 2 ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι =>
      gaussianReal 0 1) = Fintype.card ι * ∑' p, β p ^ 2 := by
  have h := integral_mixedPSpin_hypercube_mul_mixedPSpin_hypercube H hH hβ0 hβ σ σ
  have hself := card_inv_mul_dotProduct_self_eq_one (fun i => ((σ i : ℤ) : ℝ))
    fun i => units_cast_sq (σ i)
  rw [show (fun g => H g σ ^ 2) = fun g => H g σ * H g σ from funext fun g => sq (H g σ), h,
    hself]
  simp

/-- **The free energy of the mixed `p`-spin model is sub-Gaussian**: `X_N - 𝔼 X_N` with
`X_N = N⁻¹ log Z_N`, `Z_N = ∑_σ exp (H_N(σ))`, is sub-Gaussian with parameter `2 ξ(1) / N`,
`ξ(1) = ∑ₚ β_p²`.  This is `hasSubgaussianMGF_log_sum_exp` rescaled by `N⁻¹`
(`HasSubgaussianMGF.const_mul`). -/
theorem mixedPSpin_free_energy_hasSubgaussianMGF :
    HasSubgaussianMGF
      (fun g => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (H g σ)) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ g', Real.log (∑ σ, Real.exp (H g' σ))
          ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1))
      (2 * (∑' p, β p ^ 2) / Fintype.card ι).toNNReal
      (Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hξ : 0 ≤ ∑' p, β p ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ 2 * (∑' p, β p ^ 2) / Fintype.card ι := by positivity
  have key := (hasSubgaussianMGF_log_sum_exp (mixedPSpin_hasGaussianLaw H hH hβ0 hβ)
    (fun σ => (mixedPSpin_hypercube_hyps H hH hβ0 hβ σ).1)
    (integral_mixedPSpin_eq_zero H hH hβ0 hβ) (v := Fintype.card ι * ∑' p, β p ^ 2)
    (fun σ => (integral_mixedPSpin_sq H hH hβ0 hβ σ).le) (fun _ => 0)).const_mul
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
([Panchenko, 2013, Eq. (1.42)]): for `X_N = N⁻¹ log Z_N`, `Z_N = ∑_σ exp (H_N(σ))`,
`ℙ(|X_N - 𝔼 X_N| ≥ x) ≤ 2 exp (-N x² / (4 ξ(1)))`, `ξ(1) = ∑ₚ β_p²`. -/
theorem mixedPSpin_free_energy_concentration {x : ℝ} (hx : 0 ≤ x) :
    (Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1).real
      {g | x ≤ |(Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (H g σ)) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ g', Real.log (∑ σ, Real.exp (H g' σ))
          ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1)|} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) * x ^ 2 / (4 * ∑' p, β p ^ 2)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hξ : 0 ≤ ∑' p, β p ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ 2 * (∑' p, β p ^ 2) / Fintype.card ι := by positivity
  refine ((mixedPSpin_free_energy_hasSubgaussianMGF H hH hβ0 hβ).measureReal_abs_ge_le
    hx).trans_eq ?_
  rw [Real.coe_toNNReal _ hc]
  rcases eq_or_ne (∑' p, β p ^ 2) 0 with h0 | h0
  · simp [h0]
  · congr 2
    field_simp
    ring

/-- **Variance of the free energy of the mixed `p`-spin model:** `Var(X_N) ≤ 2 ξ(1) / N`
(the book has the constant `8`). -/
theorem mixedPSpin_free_energy_variance_le :
    ∫ g, ((Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (H g σ)) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ g', Real.log (∑ σ, Real.exp (H g' σ))
          ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1)) ^ 2
      ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1) ≤
      2 * (∑' p, β p ^ 2) / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hξ : 0 ≤ ∑' p, β p ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ 2 * (∑' p, β p ^ 2) / Fintype.card ι := by positivity
  refine (mixedPSpin_free_energy_hasSubgaussianMGF H hH hβ0 hβ).integral_sq_le.trans_eq ?_
  exact Real.coe_toNNReal _ hc

end MixedPSpin

end SpinGlasses
