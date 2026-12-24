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

The mean free energy `F_N(β, η)` of the SK model with the field `η i` at the site `i` is Lipschitz
in `β²` and in `η`, with constants that do not depend on the number `N` of spins. So a limit formula
for `F_N` that holds at the points of a set also holds on its closure, if the limit is continuous.
For a constant field `h` the free energy is even in `h`.

## Main declarations

* `SpinGlasses.abs_integral_log_sum_exp_sk_replicas_site_field_sub_le`: the Lipschitz bound for
  several interacting replicas in the same disorder;
  `SpinGlasses.abs_integral_log_sum_exp_sk_replicas_sub_le` is the case of a constant field.
* `SpinGlasses.abs_sk_free_energy_site_field_sub_le`:
  `|F_N(β, η) - F_N(β', η')| ≤ |β² - β'²| / 2 + N⁻¹ ∑ i, |η i - η' i|`.
* `SpinGlasses.integral_log_sk_partition_neg_field`: the symmetry `h ↦ -h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

/-- The covariances of the SK energies at the inverse temperatures `β` and `β'` differ by at most
`N |β² - β'²| / 2`. -/
theorem abs_integral_sk_pair_field_mul_sub_le {N : ℕ} (hN : 0 < N) (β β' : ℝ) (σ τ : Fin N → ℤˣ) :
    |∫ g : FinPairs N → ℝ, ((√N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
        ((√N)⁻¹ * β * ∑ p : FinPairs N, g p * ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
      ∫ g : FinPairs N → ℝ, ((√N)⁻¹ * β' *
          ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
        ((√N)⁻¹ * β' * ∑ p : FinPairs N, g p * ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
      N * (|β ^ 2 - β' ^ 2| / 2) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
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
  exact mul_le_of_le_one_right (by positivity) h1

/-- **The free energy of `n` interacting replicas of the SK model is Lipschitz in `β²` and in the
field at each site.** The configurations `u k r` of the `n = |R|` replicas are indexed by `k`, and
the interaction `b` is arbitrary. The bound `N n² |β² - β'²| / 2 + n ∑ i, |η i - η' i|` does not
depend on `b`. -/
theorem abs_integral_log_sum_exp_sk_replicas_site_field_sub_le {κ R : Type*} [Fintype κ]
    [Nonempty κ] [Fintype R] {N : ℕ} (hN : 0 < N) (β β' : ℝ) (η η' : Fin N → ℝ)
    (u : κ → R → Fin N → ℤˣ) (b : κ → ℝ) :
    |∫ g : FinPairs N → ℝ, Real.log (∑ k, Real.exp (∑ r, (√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((u k r p.val.1 : ℤ) : ℝ) * ((u k r p.val.2 : ℤ) : ℝ)) +
        (∑ r, ∑ i, η i * ((u k r i : ℤ) : ℝ) + b k)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
      ∫ g : FinPairs N → ℝ, Real.log (∑ k, Real.exp (∑ r, (√N)⁻¹ * β' *
          (∑ p : FinPairs N, g p * ((u k r p.val.1 : ℤ) : ℝ) * ((u k r p.val.2 : ℤ) : ℝ)) +
        (∑ r, ∑ i, η' i * ((u k r i : ℤ) : ℝ) + b k)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
      Fintype.card R ^ 2 * (N * (|β ^ 2 - β' ^ 2| / 2)) +
        Fintype.card R * ∑ i, |η i - η' i| := by
  refine abs_integral_log_sum_exp_replicas_sub_le_of_covariance_of_bias
    (hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β')) (hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β))
    (integral_sk_pair_field_eq_zero N _) (integral_sk_pair_field_eq_zero N _)
    (abs_integral_sk_pair_field_mul_sub_le hN β β') u (fun k => ?_)
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ r : R, ∑ i, |η i - η' i| := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ => by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← sub_mul, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Int.abs_units_cast_le_one _))
    _ = _ := by simp

/-- **The free energy of `n` interacting replicas of the SK model is Lipschitz in `β²` and `h`,**
for a constant field. This is the case `η i = h` of
`abs_integral_log_sum_exp_sk_replicas_site_field_sub_le`. -/
theorem abs_integral_log_sum_exp_sk_replicas_sub_le {κ R : Type*} [Fintype κ] [Nonempty κ]
    [Fintype R] {N : ℕ} (hN : 0 < N) (β β' h h' : ℝ) (u : κ → R → Fin N → ℤˣ) (b : κ → ℝ) :
    |∫ g : FinPairs N → ℝ, Real.log (∑ k, Real.exp (∑ r, (√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((u k r p.val.1 : ℤ) : ℝ) * ((u k r p.val.2 : ℤ) : ℝ)) +
        (∑ r, h * ∑ i, ((u k r i : ℤ) : ℝ) + b k)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
      ∫ g : FinPairs N → ℝ, Real.log (∑ k, Real.exp (∑ r, (√N)⁻¹ * β' *
          (∑ p : FinPairs N, g p * ((u k r p.val.1 : ℤ) : ℝ) * ((u k r p.val.2 : ℤ) : ℝ)) +
        (∑ r, h' * ∑ i, ((u k r i : ℤ) : ℝ) + b k)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
      N * (Fintype.card R ^ 2 * (|β ^ 2 - β' ^ 2| / 2) + Fintype.card R * |h - h'|) := by
  have key := abs_integral_log_sum_exp_sk_replicas_site_field_sub_le hN β β' (fun _ => h)
    (fun _ => h') u b
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at key ⊢
  exact key.trans_eq (by ring)

/-- **The free energy of the SK model is a Lipschitz function of `β²` and of the fields,** uniformly
in the number `N` of spins:
`|F_N(β, η) - F_N(β', η')| ≤ |β² - β'²| / 2 + N⁻¹ ∑ i, |η i - η' i|`. -/
theorem abs_sk_free_energy_site_field_sub_le {N : ℕ} (hN : 0 < N) (β β' : ℝ) (η η' : Fin N → ℝ) :
    |(N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            ∑ i, η i * ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
      (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β' *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            ∑ i, η' i * ((σ i : ℤ) : ℝ)))
              ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
      |β ^ 2 - β' ^ 2| / 2 + (N : ℝ)⁻¹ * ∑ i, |η i - η' i| := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have key := abs_integral_log_sum_exp_sk_replicas_site_field_sub_le hN β β' η η'
    (fun (σ : Fin N → ℤˣ) (_ : Unit) => σ) 0
  simp only [Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply, add_zero, Fintype.card_unit,
    Nat.cast_one, one_pow, one_mul] at key
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hNR), inv_mul_le_iff₀ hNR]
  exact key.trans_eq (by field_simp)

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
