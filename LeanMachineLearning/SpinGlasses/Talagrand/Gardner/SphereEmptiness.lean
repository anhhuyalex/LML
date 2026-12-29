/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearInequalities

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.CriticalDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Above the critical density no point of the sphere satisfies the constraints

Let `g k`, for `k` in a finite set of `M` elements, be independent standard Gaussian vectors in a
Euclidean space of dimension `N`, and let `τ` be a real threshold of either sign. If `M ≥ α₀ N`
with `α₀` greater than the critical density of `τ`, then no unit vector `u` satisfies
`τ ≤ ⟪g k, u⟫` for all `k`, outside an event of probability `K exp (-N / K)`. This is the statement
of Conjecture 8.4.4 in Talagrand's book. It follows from Gordon's inequality.

At the critical density itself the volume is only known to be smaller than every exponential:
see `SpinGlasses.exists_measureReal_exp_neg_le_gardnerVolume_le`.

## Main results

* `SpinGlasses.exists_measureReal_exists_norm_eq_one_forall_le_inner_le`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Conjecture 8.4.4.
* Y. Gordon, *Some inequalities for Gaussian processes and applications*, Israel J. Math. 50
  (1985), 265-289.
* M. Stojnic, *Another look at the Gardner problem*, arXiv:1306.3979, 2013.
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped Real RealInnerProductSpace

namespace SpinGlasses

/-- **Above the critical density the constraints have no solution on the sphere** (Talagrand,
Conjecture 8.4.4). Let `τ` be real and let `α₀` be greater than the critical density of `τ`. If
there are at least `α₀ dim E` independent standard Gaussian vectors `g k` in `E` and all thresholds
are at least `τ`, then the probability that some unit vector `u` satisfies `τ' k ≤ ⟪g k, u⟫` for all
`k` is at most `K exp (-dim E / K)`, where `K` depends only on `τ` and `α₀`. -/
theorem exists_measureReal_exists_norm_eq_one_forall_le_inner_le {τ α₀ : ℝ}
    (hα₀ : gardnerCriticalDensity τ < α₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      α₀ * finrank ℝ E ≤ Fintype.card ι → ∀ τ' : ι → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun _ : ι => stdGaussian E).real {g | ∃ u : E, ‖u‖ = 1 ∧ ∀ k, τ' k ≤ ⟪g k, u⟫} ≤
        K * Real.exp (-finrank ℝ E / K) := by
  set I : ℝ := ∫ z, max (z + τ) 0 ^ 2 ∂gaussianReal 0 1 with hI
  have hI0 : 0 < I := integral_max_add_zero_sq_pos τ
  have h1 : 1 < √(α₀ * I) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    exact (inv_lt_iff_one_lt_mul₀ hI0).1 (by rwa [gardnerCriticalDensity_def] at hα₀)
  have hη : 0 < √(α₀ * I) - 1 := sub_pos.2 h1
  refine ⟨max 4 (8 * π ^ 2 / (√(α₀ * I) - 1) ^ 2), by positivity,
    fun ι E _ _ _ _ _ _ hM τ' hτ' => ?_⟩
  have hA := isStandardGaussianOperator_of_iIndepFun
    (P := Measure.pi fun _ : ι => stdGaussian E) (g := fun k g => g k)
    (fun k => (measurePreserving_eval (fun _ : ι => stdGaussian E) k).hasLaw)
    (iIndepFun_pi (X := fun _ : ι => id) fun _ => aemeasurable_id)
  have hsum : (1 + (√(α₀ * I) - 1)) ^ 2 * finrank ℝ E ≤
      ∑ k, ∫ z, max (τ' k + z) 0 ^ 2 ∂gaussianReal 0 1 := by
    rw [add_sub_cancel, Real.sq_sqrt (Real.sqrt_pos.1 (one_pos.trans h1)).le]
    calc α₀ * I * finrank ℝ E = α₀ * finrank ℝ E * I := by ring
      _ ≤ Fintype.card ι * I := mul_le_mul_of_nonneg_right hM hI0.le
      _ = ∑ _k : ι, I := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        simp_rw [add_comm (τ' k)]
        exact integral_max_add_zero_sq_strictMono.monotone (hτ' k)
  refine (hA.measureReal_exists_norm_eq_one_le_exp_finrank τ' hη.le hsum).trans ?_
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (le_max_right _ _)).trans_eq ?_
  field_simp

end SpinGlasses
