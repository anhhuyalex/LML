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
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian

/-!
# Linearization of the exponential of a square by a Gaussian vector in a ball

For a standard Gaussian vector `z` in a Euclidean space, `exp (‖a‖ ^ 2 / 2) = 𝔼 exp ⟪z, a⟫`. This
identity makes an energy that is quadratic in `a` linear, at the cost of an average over all `z`.
Here the average is restricted to a ball. The restriction costs only the factor `2` if the squared
radius is at least four times the dimension plus `4 ‖a‖ ^ 2`: under the measure with the density
`exp (⟪z, a⟫ - ‖a‖ ^ 2 / 2)`, the vector `z` is Gaussian with mean `a`, and it is in the ball with
probability at least `1 / 2` by Markov's inequality.

## Main results

* `ProbabilityTheory.integral_indicator_exp_inner_stdGaussian`: the restriction to a measurable set.
* `ProbabilityTheory.exp_half_norm_sq_le_two_mul_integral_indicator`: the inequality for a ball.
* `ProbabilityTheory.exp_half_norm_sq_le_four_mul_integral_indicator`: if the coordinates of `a` are
  small, then the coordinates of `z` can also be restricted to small values.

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

/-- **Linearization on a set.** The mean of `exp ⟪z, a⟫` over the event `z ∈ S` is
`exp (‖a‖ ^ 2 / 2)` times the probability that `z + a ∈ S`. -/
theorem integral_indicator_exp_inner_stdGaussian (a : F) {S : Set F} (hS : MeasurableSet S) :
    ∫ z, S.indicator (fun z => Real.exp ⟪z, a⟫) z ∂stdGaussian F =
      Real.exp (‖a‖ ^ 2 / 2) * (stdGaussian F).real {x | x + a ∈ S} := by
  have hcm := integral_exp_inner_sub_mul_stdGaussian a (S.indicator 1)
  have h1 : ∫ x, S.indicator (1 : F → ℝ) (x + a) ∂stdGaussian F =
      (stdGaussian F).real {x | x + a ∈ S} := by
    have h : MeasurableSet {x : F | x + a ∈ S} := measurable_add_const a hS
    rw [← integral_indicator_one h]
    rfl
  have h2 (z : F) : Real.exp (⟪z, a⟫ - ‖a‖ ^ 2 / 2) * S.indicator 1 z =
      Real.exp (-(‖a‖ ^ 2 / 2)) * S.indicator (fun z => Real.exp ⟪z, a⟫) z := by
    by_cases hz : z ∈ S
    · simp only [indicator_of_mem hz, Pi.one_apply, mul_one]
      rw [sub_eq_neg_add, Real.exp_add]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero]
  simp only [h2, integral_const_mul, h1] at hcm
  rw [← hcm, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_pos _).ne']

/-- If `T ≥ 4 (dim F + ‖a‖ ^ 2)`, then `‖z + a‖ ^ 2 ≤ T` with probability at least `1 / 2`. -/
private theorem one_half_le_measureReal_norm_add_sq_le (a : F) {T : ℝ}
    (hT : 4 * (finrank ℝ F + ‖a‖ ^ 2) ≤ T) :
    1 / 2 ≤ (stdGaussian F).real {x | ‖x + a‖ ^ 2 ≤ T} := by
  have hS : MeasurableSet {x : F | ‖x + a‖ ^ 2 ≤ T} := measurableSet_le (by fun_prop) (by fun_prop)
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

/-- **Linearization of the exponential of a square by a Gaussian vector in a ball.** Let `F` be a
finite-dimensional inner product space, let `a : F`, and let `T ≥ 4 (dim F + ‖a‖ ^ 2)`. Then
`exp (‖a‖ ^ 2 / 2)` is at most twice the mean of `exp ⟪z, a⟫` over the event `‖z‖ ^ 2 ≤ T`, for a
standard Gaussian vector `z`. -/
theorem exp_half_norm_sq_le_two_mul_integral_indicator (a : F) {T : ℝ}
    (hT : 4 * (finrank ℝ F + ‖a‖ ^ 2) ≤ T) :
    Real.exp (‖a‖ ^ 2 / 2) ≤ 2 * ∫ z, {z : F | ‖z‖ ^ 2 ≤ T}.indicator
      (fun z => Real.exp ⟪z, a⟫) z ∂stdGaussian F := by
  rw [integral_indicator_exp_inner_stdGaussian a (measurableSet_le (by fun_prop) (by fun_prop))]
  have h := mul_le_mul_of_nonneg_left (one_half_le_measureReal_norm_add_sq_le a hT)
    (Real.exp_pos (‖a‖ ^ 2 / 2)).le
  simp only [mem_ofPred_eq]
  linarith

/-- **Linearization by a Gaussian vector with small coordinates.** Let `T ≥ 4 (|ι| + ‖a‖ ^ 2)` and
let the coordinates of `a` be at most `r / 2` in absolute value, where
`8 |ι| exp (-(r / 2) ^ 2 / 2) ≤ 1`. Then `exp (‖a‖ ^ 2 / 2)` is at most four times the mean of
`exp ⟪z, a⟫` over the event that `‖z‖ ^ 2 ≤ T` and that all coordinates of `z` are at most `r` in
absolute value, for a standard Gaussian vector `z`. -/
theorem exp_half_norm_sq_le_four_mul_integral_indicator {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι) {T r : ℝ} (hT : 4 * (Fintype.card ι + ‖a‖ ^ 2) ≤ T) (hr0 : 0 ≤ r)
    (ha : ∀ i, |a i| ≤ r / 2) (hr : 8 * Fintype.card ι * Real.exp (-(r / 2) ^ 2 / 2) ≤ 1) :
    Real.exp (‖a‖ ^ 2 / 2) ≤ 4 * ∫ z, {z : EuclideanSpace ℝ ι | ‖z‖ ^ 2 ≤ T ∧
      ∀ i, |z i| ≤ r}.indicator (fun z => Real.exp ⟪z, a⟫) z ∂stdGaussian _ := by
  have hB : MeasurableSet {z : EuclideanSpace ℝ ι | ‖z‖ ^ 2 ≤ T} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hC : MeasurableSet {z : EuclideanSpace ℝ ι | ∀ i, |z i| ≤ r} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)
  have hBC : MeasurableSet {z : EuclideanSpace ℝ ι | ‖z‖ ^ 2 ≤ T ∧ ∀ i, |z i| ≤ r} := hB.inter hC
  rw [integral_indicator_exp_inner_stdGaussian a hBC]
  have h1 := one_half_le_measureReal_norm_add_sq_le a (T := T) (by rwa [finrank_euclideanSpace])
  have h2 (i : ι) : (stdGaussian (EuclideanSpace ℝ ι)).real {x | r / 2 ≤ |x i|} ≤
      2 * Real.exp (-(r / 2) ^ 2 / 2) := by
    have hmp := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).comp
      (TauCeti.Probability.measurePreserving_ofLp_stdGaussian (ι := ι))
    rw [show {x : EuclideanSpace ℝ ι | r / 2 ≤ |x i|} =
      (Function.eval i ∘ WithLp.ofLp) ⁻¹' {y : ℝ | r / 2 ≤ |y|} from rfl,
      hmp.measureReal_preimage (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet]
    exact ((hasSubgaussianMGF_id_gaussianReal 1).measureReal_abs_ge_le (by positivity)).trans_eq
      (by simp)
  have hsub : {x : EuclideanSpace ℝ ι | ‖x + a‖ ^ 2 ≤ T} ⊆
      {x | x + a ∈ {z : EuclideanSpace ℝ ι | ‖z‖ ^ 2 ≤ T ∧ ∀ i, |z i| ≤ r}} ∪
        ⋃ i, {x | r / 2 ≤ |x i|} := fun x hx => by
    by_cases h : ∃ i, r / 2 ≤ |x i|
    · exact .inr (mem_iUnion.2 h)
    · refine .inl ⟨hx, fun i => ?_⟩
      have h3 := not_le.1 (not_exists.1 h i)
      exact (abs_add_le (x i) (a i)).trans (by linarith [ha i])
  have h3 := (h1.trans (measureReal_mono hsub)).trans ((measureReal_union_le _ _).trans
    (add_le_add_right ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun i _ => h2 i)) _))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  have h4 : 1 / 4 ≤ (stdGaussian (EuclideanSpace ℝ ι)).real
    {x | x + a ∈ {z : EuclideanSpace ℝ ι | ‖z‖ ^ 2 ≤ T ∧ ∀ i, |z i| ≤ r}} := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (‖a‖ ^ 2 / 2)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 zero_le_four)
  linarith

end ProbabilityTheory
