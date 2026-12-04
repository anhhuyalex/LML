/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionFiniteAtoms
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussian
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled

/-!
# The Hubbard--Stratonovitch transform: the density of the smoothed Gibbs measure

Talagrand, Section 4.2, (4.31)--(4.34) and Lemma 4.2.1. Let `ι` be a finite set of sites,
`N = card ι`, `η : ι → E` rows in a finite-dimensional real inner product space, `h : ι → ℝ` a
field, `β > 0`, and `m σ = N⁻¹ ∑ i, σ i • η i` the magnetization vector. The Gibbs measure of the
Hopfield energy pushed to `E` by `m` is the atomic measure `∑ σ, w σ • δ_{m σ}` with
`w σ = exp (β N ‖m σ‖² / 2 + ∑ i, h i σ i)`. Convolving it with the Gaussian of variance
`1 / (β N)` gives a measure with Lebesgue density proportional to `exp ψ`, where
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2`.

* `SpinGlasses.neg_hamiltonian_sub_eq_exponent`: the algebra behind the completion of squares.
* `SpinGlasses.hopfield_gibbs_conv_gaussian_eq_withDensity`: the density (4.33)--(4.34).
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SpinGlasses

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Completing the square (4.34).** With `a = β N` and `m = N⁻¹ ∑ σ i • η i`,
`a ‖m‖² / 2 + ∑ h i σ i - a ‖z - m‖² / 2 = -a ‖z‖² / 2 + ∑ σ i (β ⟪η i, z⟫ + h i)`. -/
theorem neg_hamiltonian_sub_eq_exponent (η : ι → E) (β : ℝ) (h : ι → ℝ) (σ : ι → ℤˣ) (z : E) :
    β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
      ∑ i, h i * ((σ i : ℤ) : ℝ) -
      β * Fintype.card ι * ‖z - (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 / 2 =
    -(β * Fintype.card ι * ‖z‖ ^ 2 / 2) +
      ∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i) := by
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h0
  set m : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i with hm
  have hzm : ⟪z, m⟫ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * ⟪η i, z⟫ := by
    rw [hm, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm]
  have hsum : ∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i) =
      β * ∑ i, ((σ i : ℤ) : ℝ) * ⟪η i, z⟫ + ∑ i, h i * ((σ i : ℤ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hlin : (β * (Fintype.card ι : ℝ)) * ⟪z, m⟫ = β * ∑ i, ((σ i : ℤ) : ℝ) * ⟪η i, z⟫ := by
    rw [hzm]
    field_simp
  rw [norm_sub_sq_real z m, hsum]
  linear_combination hlin

variable [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The smoothed Gibbs measure has an explicit density (Talagrand (4.33)--(4.34), Lemma 4.2.1).**
For `β > 0`, rows `η i` and fields `h i`, the convolution of the pushforward of the Gibbs weights
by the magnetization `m σ = N⁻¹ ∑ σ i • η i` with the Gaussian of variance `1 / (β N)` has Lebesgue
density `(β N / (2 π)) ^ (d / 2) 2 ^ N exp (ψ z)`, where
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2` and `d = dim E`. -/
theorem hopfield_gibbs_conv_gaussian_eq_withDensity (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) :
    (∑ σ : ι → ℤˣ, ENNReal.ofReal (Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ))) •
        Measure.dirac ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i)) ∗
      (stdGaussian E).map (fun g => (Real.sqrt (β * Fintype.card ι))⁻¹ • g) =
    (volume : Measure E).withDensity fun z => ENNReal.ofReal
      ((β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * 2 ^ Fintype.card ι *
        Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2)) := by
  have ha : 0 < β * Fintype.card ι := by positivity
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity ha,
    Measure.sum_smul_dirac_conv_withDensity (μ := volume) _ _ (by fun_prop)]
  congr 1
  funext z
  set C : ℝ := (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => by positivity)]
  congr 1
  have hterm : ∀ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)) *
      (C * Real.exp (-(β * Fintype.card ι *
        ‖z - (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 / 2))) =
      C * Real.exp (-(β * Fintype.card ι * ‖z‖ ^ 2 / 2)) *
        Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i)) := fun σ => by
    have := neg_hamiltonian_sub_eq_exponent η β h σ z
    rw [mul_left_comm, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
    congr 2
    linear_combination this
  simp_rw [hterm]
  rw [← Finset.mul_sum, decoupled_partition_function_eq]
  have hcosh : ∏ i, Real.cosh (β * ⟪η i, z⟫ + h i) =
      Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
  rw [hcosh, sub_eq_add_neg, Real.exp_add, ← neg_div]
  ring

end SpinGlasses
