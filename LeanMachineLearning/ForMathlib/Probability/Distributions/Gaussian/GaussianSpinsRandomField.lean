/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt

/-!
# Independent Gaussian spins in a Gaussian field

For the energy `s ∑ i, g i σ i - κ ‖σ‖²` with a standard Gaussian vector `g`, the mean of the
logarithm of the partition function is `n (log (π / κ) / 2 + s² / (4 κ))`, where `n` is the number
of spins.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The linear term of the energy is an inner product. -/
private theorem mul_sum_sub_mul_sq_norm_eq (κ s : ℝ) (g : ι → ℝ) (σ : EuclideanSpace ℝ ι) :
    s * ∑ i, g i * σ i - κ * ‖σ‖ ^ 2 = -κ * ‖σ‖ ^ 2 + ⟪WithLp.toLp 2 fun i => s * g i, σ⟫ := by
  rw [PiLp.inner_apply, Finset.mul_sum, neg_mul, neg_add_eq_sub]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The Boltzmann factor of independent spins with a field is integrable. -/
theorem integrable_exp_mul_sum_sub_mul_sq_norm {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (g : ι → ℝ) :
    Integrable fun σ : EuclideanSpace ℝ ι =>
      Real.exp (s * ∑ i, g i * σ i - κ * ‖σ‖ ^ 2) := by
  simpa only [mul_sum_sub_mul_sq_norm_eq] using integrable_exp_neg_mul_sq_norm_add_inner hκ _

/-- The logarithm of the partition function of independent spins with the energy
`s ∑ i, g i σ i - κ ‖σ‖²`. -/
theorem log_integral_exp_mul_sum_sub_mul_sq_norm {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (g : ι → ℝ) :
    Real.log (∫ σ : EuclideanSpace ℝ ι, Real.exp (s * ∑ i, g i * σ i - κ * ‖σ‖ ^ 2)) =
      Fintype.card ι / 2 * Real.log (Real.pi / κ) + s ^ 2 / (4 * κ) * ∑ i, g i ^ 2 := by
  have h2 : 0 < Real.pi / κ := div_pos Real.pi_pos hκ
  simp only [mul_sum_sub_mul_sq_norm_eq]
  rw [integral_exp_neg_mul_sq_norm_add_inner hκ, finrank_euclideanSpace,
    Real.log_mul (Real.rpow_pos_of_pos h2 _).ne' (Real.exp_pos _).ne']
  rw [Real.log_rpow h2,
    Real.log_exp, EuclideanSpace.real_norm_sq_eq]
  simp only [mul_pow, ← Finset.mul_sum]
  ring

/-- **The free energy of independent spins in a Gaussian field.** The mean of the logarithm of the
partition function with the energy `s ∑ i, g i σ i - κ ‖σ‖²` is
`n (log (π / κ) / 2 + s² / (4 κ))` for `n` spins. -/
theorem integrable_and_integral_log_integral_exp_mul_sum_sub_mul_sq_norm {κ : ℝ} (hκ : 0 < κ)
    (s : ℝ) :
    Integrable (fun g : ι → ℝ => Real.log (∫ σ : EuclideanSpace ℝ ι,
        Real.exp (s * ∑ i, g i * σ i - κ * ‖σ‖ ^ 2))) (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ g : ι → ℝ, Real.log (∫ σ : EuclideanSpace ℝ ι,
        Real.exp (s * ∑ i, g i * σ i - κ * ‖σ‖ ^ 2)) ∂(Measure.pi fun _ => gaussianReal 0 1) =
          Fintype.card ι * (Real.log (Real.pi / κ) / 2 + s ^ 2 / (4 * κ)) := by
  simp only [log_integral_exp_mul_sum_sub_mul_sq_norm hκ]
  have hi (i : ι) : Integrable (fun g : ι → ℝ => g i ^ 2) (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x ^ 2)
      (memLp_id_gaussianReal 2).integrable_sq
  have h1 (i : ι) : ∫ g : ι → ℝ, g i ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) = 1 :=
    (integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x ^ 2)
      (by fun_prop)).trans integral_sq_gaussianReal_zero_one
  have hS := (integrable_finsetSum Finset.univ fun i _ => hi i).const_mul (s ^ 2 / (4 * κ))
  refine ⟨(integrable_const _).add hS, ?_⟩
  rw [integral_add (integrable_const _) hS, integral_const, probReal_univ]
  rw [one_smul,
    integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring
