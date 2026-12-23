/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField

/-!
# The dependence of the SK free energy on the inverse temperature and the field

The mean free energy `F_N(β, h)` of the SK model is Lipschitz in `β²` and in `h`, with constants
that do not depend on the number `N` of spins. So a limit formula for `F_N` that holds at the points
of a set also holds on its closure, if the limit is continuous. Moreover `F_N` is even in `h`.

## Main declarations

* `SpinGlasses.abs_sk_free_energy_sub_le`: `|F_N(β, h) - F_N(β', h')| ≤ |β² - β'²| / 2 + |h - h'|`.
* `SpinGlasses.integral_log_sk_partition_neg_field`: the symmetry `h ↦ -h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

/-- **The free energy of the SK model is a Lipschitz function of `β²` and `h`,** uniformly in the
number `N` of spins: `|F_N(β, h) - F_N(β', h')| ≤ |β² - β'²| / 2 + |h - h'|`. -/
theorem abs_sk_free_energy_sub_le {N : ℕ} (hN : 0 < N) (β β' h h' : ℝ) :
    |(N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
      (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β' *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h' * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
      |β ^ 2 - β' ^ 2| / 2 + |h - h'| := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have key := abs_integral_log_sum_exp_sub_le_of_covariance_of_bias
    (hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β')) (hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β))
    (integral_sk_pair_field_eq_zero N _) (integral_sk_pair_field_eq_zero N _)
    (δ := N * (|β ^ 2 - β' ^ 2| / 2)) (fun σ τ => by
      rw [integral_sk_pair_field_mul_eq_overlap hN, integral_sk_pair_field_mul_eq_overlap hN]
      set r := (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))
      have hr : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2
        (abs_inv_mul_units_dotProduct_le_one (by simp) σ τ)
      have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hN)
      have hN2 : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have h1 : |r ^ 2 - (N : ℝ)⁻¹| ≤ 1 := abs_le.2 ⟨by linarith [sq_nonneg r], by linarith⟩
      rw [show N * β ^ 2 / 2 * (r ^ 2 - (N : ℝ)⁻¹) - N * β' ^ 2 / 2 * (r ^ 2 - (N : ℝ)⁻¹) =
        N * ((β ^ 2 - β' ^ 2) / 2) * (r ^ 2 - (N : ℝ)⁻¹) by ring, abs_mul, abs_mul,
        abs_of_pos hNR, abs_div, abs_two]
      exact mul_le_of_le_one_right (by positivity) h1) (h := fun σ => h' * ∑ i, ((σ i : ℤ) : ℝ))
    (h' := fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)) (ε := N * |h - h'|) (fun σ => by
      rw [← sub_mul, abs_mul, mul_comm]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => Int.abs_units_cast_le_one _).trans_eq ?_)
      simp)
  rwa [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hNR), inv_mul_le_iff₀ hNR, mul_add]

/-- The free energy of the SK model is an even function of the external field: reverse all spins. -/
theorem integral_log_sk_partition_neg_field (N : ℕ) (c h : ℝ) :
    ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (c *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            -h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (c *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  refine integral_congr_ae (.of_forall fun g => congrArg Real.log ?_)
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun σ => ?_
  simp

end SpinGlasses
