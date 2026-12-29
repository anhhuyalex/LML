/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianShift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The external field of the Shcherbina-Tirozzi model as a shift

In the Shcherbina-Tirozzi model with confinement `κ`, the configuration is `σ = b x`, where `x` is a
standard Gaussian vector and `b = 1 / √(2 κ)`. The factor `exp (h ⟪g₀, σ⟫)` of the external field
turns `σ` into `b (x + b h g₀)` and multiplies the partition function by
`exp (h² ‖g₀‖² / (4 κ))`. Both for potentials `u k` and for hard constraints, the partition function
is therefore an average over a standard Gaussian vector, with a shift that depends on `g₀` only.

## Main results

* `SpinGlasses.integral_exp_neg_shcherbinaTirozziHamiltonian_eq_shift`: potentials `u k`.
* `SpinGlasses.setIntegral_hardConstraint_eq_shift`: hard constraints.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The external field as a shift, for a real function of the configuration. -/
private theorem integral_mul_exp_field_eq_shift {κ : ℝ} (hκ : 0 < κ) (h : ℝ) (g₀ : Fin N → ℝ)
    (f : ℝ^N → ℝ) :
    ∫ σ, Real.exp (h * ∑ i, g₀ i * σ i) * f σ
        ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) =
      Real.exp (h ^ 2 * ‖WithLp.toLp 2 g₀‖ ^ 2 / (4 * κ)) *
        ∫ x, f ((Real.sqrt (2 * κ))⁻¹ •
          (x + ((Real.sqrt (2 * κ))⁻¹ * h) • WithLp.toLp 2 g₀)) ∂stdGaussian (ℝ^N) := by
  have h1 := integral_smul_exp_inner_map_inv_sqrt_smul_stdGaussian (s := 2 * κ) (by positivity)
    (h • WithLp.toLp 2 g₀) f
  have h2 (σ : ℝ^N) : ⟪h • WithLp.toLp 2 g₀, σ⟫ = h * ∑ i, g₀ i * σ i := by
    rw [real_inner_smul_left, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [h2, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul] at h1
  rw [h1]
  ring_nf

/-- The normalized local field in inner product form. -/
private theorem sum_mul_eq_inner (g : Fin N → ℝ) (σ : ℝ^N) :
    ∑ i, g i * σ i = ⟪WithLp.toLp 2 g, σ⟫ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **The partition function of potentials, with the external field as a shift.** -/
theorem integral_exp_neg_shcherbinaTirozziHamiltonian_eq_shift {κ : ℝ} (hκ : 0 < κ) (h : ℝ)
    (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    ∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) =
      (Real.pi / κ) ^ ((N : ℝ) / 2) * (Real.exp (h ^ 2 * ‖WithLp.toLp 2 g₀‖ ^ 2 / (4 * κ)) *
        ∫ x : ℝ^N, Real.exp (∑ k, u k ((Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (g k),
          (Real.sqrt (2 * κ))⁻¹ • (x + ((Real.sqrt (2 * κ))⁻¹ * h) • WithLp.toLp 2 g₀)⟫))
          ∂stdGaussian (ℝ^N)) := by
  have hc (x : ℝ) : (Real.pi / κ) ^ ((N : ℝ) / 2) *
      ((2 * κ / (2 * Real.pi)) ^ ((Module.finrank ℝ (ℝ^N) : ℝ) / 2) * x) = x := by
    have h1 : 2 * κ / (2 * Real.pi) = (Real.pi / κ)⁻¹ := by field_simp
    rw [finrank_euclideanSpace_fin, h1, Real.inv_rpow (by positivity),
      mul_inv_cancel_left₀ (by positivity)]
  rw [← integral_mul_exp_field_eq_shift hκ h g₀ fun σ : ℝ^N =>
    Real.exp (∑ k, u k ((Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (g k), σ⟫)),
    integral_map_inv_sqrt_smul_stdGaussian (by positivity), hc]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [← sum_mul_eq_inner, ← Real.exp_add, shcherbinaTirozziHamiltonian]
  congr 1
  ring

/-- **The partition function of hard constraints, with the external field as a shift.** -/
theorem setIntegral_hardConstraint_eq_shift {κ : ℝ} (hκ : 0 < κ) (h : ℝ) (τ : Fin M → ℝ)
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i},
        Real.exp (h * ∑ i, g₀ i * σ i)
        ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) =
      Real.exp (h ^ 2 * ‖WithLp.toLp 2 g₀‖ ^ 2 / (4 * κ)) *
        (stdGaussian (ℝ^N)).real {x | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (g k),
          (Real.sqrt (2 * κ))⁻¹ •
            (x + ((Real.sqrt (2 * κ))⁻¹ * h) • WithLp.toLp 2 g₀)⟫} := by
  simp only [sum_mul_eq_inner (g _)]
  set C := {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (g k), σ⟫} with hC
  have hCm : MeasurableSet C := by
    simp only [hC, ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have h1 := integral_mul_exp_field_eq_shift hκ h g₀ (C.indicator 1)
  have h2 (σ : ℝ^N) : Real.exp (h * ∑ i, g₀ i * σ i) * C.indicator 1 σ =
      C.indicator (fun σ => Real.exp (h * ∑ i, g₀ i * σ i)) σ := by
    by_cases hσ : σ ∈ C <;> simp [hσ]
  simp only [h2] at h1
  rw [integral_indicator hCm] at h1
  rw [h1]
  congr 1
  exact integral_indicator_one (hCm.preimage (f := fun x : ℝ^N => (Real.sqrt (2 * κ))⁻¹ •
    (x + ((Real.sqrt (2 * κ))⁻¹ * h) • WithLp.toLp 2 g₀)) (by fun_prop))

end SpinGlasses
