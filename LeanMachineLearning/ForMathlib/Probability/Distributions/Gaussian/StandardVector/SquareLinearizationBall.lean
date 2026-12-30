/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LinearEstimator
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Linearization of the exponential of a square by a Gaussian vector in a ball

For a standard Gaussian vector `z` in a Euclidean space, `exp (‖a‖ ^ 2 / 2) = 𝔼 exp ⟪z, a⟫`. This
identity makes an energy that is quadratic in `a` linear, at the cost of an average over all `z`.
Here the average is restricted to a ball. The restriction costs only the factor `2` if the squared
radius is at least four times the dimension plus `4 ‖a‖ ^ 2`: under the measure with the density
`exp (⟪z, a⟫ - ‖a‖ ^ 2 / 2)`, the vector `z` is Gaussian with mean `a`, and it is in the ball with
probability at least `1 / 2` by Markov's inequality.

## Main results

* `ProbabilityTheory.exp_half_norm_sq_le_two_mul_integral_indicator`: the inequality.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, 2011], Chapter 4, for the Gaussian
  linearization of the Hopfield model without the restriction to a ball.
-/

public section

open MeasureTheory Set Module
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Linearization of the exponential of a square by a Gaussian vector in a ball.** Let `F` be a
finite-dimensional inner product space, let `a : F`, and let `T ≥ 4 (dim F + ‖a‖ ^ 2)`. Then
`exp (‖a‖ ^ 2 / 2)` is at most twice the mean of `exp ⟪z, a⟫` over the event `‖z‖ ^ 2 ≤ T`, for a
standard Gaussian vector `z`. -/
theorem exp_half_norm_sq_le_two_mul_integral_indicator (a : F) {T : ℝ}
    (hT : 4 * (finrank ℝ F + ‖a‖ ^ 2) ≤ T) :
    Real.exp (‖a‖ ^ 2 / 2) ≤ 2 * ∫ z, {z : F | ‖z‖ ^ 2 ≤ T}.indicator
      (fun z => Real.exp ⟪z, a⟫) z ∂stdGaussian F := by
  have hS : MeasurableSet {x : F | ‖x + a‖ ^ 2 ≤ T} := measurableSet_le (by fun_prop) (by fun_prop)
  have hhalf : 1 / 2 ≤ (stdGaussian F).real {x | ‖x + a‖ ^ 2 ≤ T} := by
    rcases subsingleton_or_nontrivial F with hF | hF
    · have : {x : F | ‖x + a‖ ^ 2 ≤ T} = univ := eq_univ_of_forall fun x => by
        have h0 : ‖x + a‖ ^ 2 = 0 := by simp [Subsingleton.elim (x + a) 0]
        exact h0.le.trans (le_trans (by positivity) hT)
      rw [this, probReal_univ]
      norm_num
    have hd : (0 : ℝ) < finrank ℝ F := Nat.cast_pos.2 finrank_pos
    have hsub : {x : F | ‖x + a‖ ^ 2 ≤ T}ᶜ ⊆ {x | 2 * (finrank ℝ F : ℝ) ≤ ‖x‖ ^ 2} := fun x hx => by
      have h1 : T < ‖x + a‖ ^ 2 := not_le.1 hx
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x a) 2).trans
        (add_sq_le (a := ‖x‖) (b := ‖a‖))
      exact show 2 * (finrank ℝ F : ℝ) ≤ ‖x‖ ^ 2 by linarith [sq_nonneg ‖a‖]
    have hi : Integrable (fun x : F => ‖x‖ ^ 2) (stdGaussian F) :=
      (IsGaussian.memLp_id (stdGaussian F) 2 (by simp)).integrable_norm_pow two_ne_zero
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian F)
      (ae_of_all _ fun x : F => sq_nonneg ‖x‖) hi (2 * finrank ℝ F)
    rw [TauCeti.Probability.integral_norm_sq_stdGaussian] at hM
    have h3 := (measureReal_mono hsub).trans ((le_div_iff₀' (by positivity)).2 hM)
    rw [probReal_compl_eq_one_sub hS] at h3
    have h4 : (finrank ℝ F : ℝ) / (2 * finrank ℝ F) = 1 / 2 := by field_simp
    linarith
  have hcm := integral_exp_inner_sub_mul_stdGaussian a ({z : F | ‖z‖ ^ 2 ≤ T}.indicator 1)
  have h1 : ∫ x, {z : F | ‖z‖ ^ 2 ≤ T}.indicator (1 : F → ℝ) (x + a) ∂stdGaussian F =
      (stdGaussian F).real {x | ‖x + a‖ ^ 2 ≤ T} := by
    rw [← integral_indicator_one hS]
    rfl
  have h2 (z : F) : Real.exp (⟪z, a⟫ - ‖a‖ ^ 2 / 2) * {z : F | ‖z‖ ^ 2 ≤ T}.indicator 1 z =
      Real.exp (-(‖a‖ ^ 2 / 2)) * {z : F | ‖z‖ ^ 2 ≤ T}.indicator (fun z => Real.exp ⟪z, a⟫) z := by
    by_cases hz : z ∈ {z : F | ‖z‖ ^ 2 ≤ T}
    · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, mul_one, sub_eq_neg_add,
        Real.exp_add]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero]
  simp only [h2, integral_const_mul, h1] at hcm
  have h3 := mul_le_mul_of_nonneg_left (hhalf.trans_eq hcm.symm) (Real.exp_pos (‖a‖ ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
  linarith

end ProbabilityTheory
