/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LaplaceTransformSublevel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The volume of a set in balls and its Gaussian measures

Let `C` be a measurable subset of a Euclidean space of dimension `d`. The volumes of
`C ∩ {‖x‖² ≤ r d}`, `r > 0`, and the measures of `C` for the centered Gaussian measures of variance
`1 / (2 κ)`, `κ > 0`, determine each other on the exponential scale in `d`: they are a distribution
function and its Laplace transform. The statements compare exponentials and not logarithms, since
the volume can be zero.

## Main results

* `ProbabilityTheory.setLIntegral_exp_neg_mul_sq_norm`: the Gaussian measure of a set as a Lebesgue
  integral of `exp (-κ ‖x‖²)`.
* `ProbabilityTheory.volume_real_inter_sq_norm_le_le_exp`: an upper bound for the volume from one
  Gaussian measure.
* `ProbabilityTheory.exists_exp_lt_volume_real_inter_sq_norm_le`: a lower bound for the volume in
  some ball from one Gaussian measure.
* `ProbabilityTheory.volume_real_sq_norm_le_le_exp`: the volume of a ball of squared radius `r d` is
  at most `(2 π e r) ^ (d / 2)`.
-/

public section

open MeasureTheory Set Module
open scoped Real ENNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A Lebesgue integral of `exp (-κ ‖x‖²)` over a set is a Gaussian measure of the set.** -/
theorem setLIntegral_exp_neg_mul_sq_norm {κ : ℝ} (hκ : 0 < κ) {B : Set E} (hB : MeasurableSet B) :
    ∫⁻ x in B, ENNReal.ofReal (Real.exp (-κ * ‖x‖ ^ 2)) =
      ENNReal.ofReal ((π / κ) ^ ((finrank ℝ E : ℝ) / 2)) *
        (stdGaussian E).map (fun x => (√(2 * κ))⁻¹ • x) B := by
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity (by positivity), withDensity_apply _ hB,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have h : π / κ * (2 * κ / (2 * π)) = 1 := by field_simp
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity)]
  simp only [h, Real.one_rpow, one_mul]
  congr 2
  ring

private theorem setLIntegral_exp_neg_mul_sq_norm_eq_ofReal {κ : ℝ} (hκ : 0 < κ) {B : Set E}
    (hB : MeasurableSet B) :
    ∫⁻ x in B, ENNReal.ofReal (Real.exp (-κ * ‖x‖ ^ 2)) =
      ENNReal.ofReal ((π / κ) ^ ((finrank ℝ E : ℝ) / 2) *
        ((stdGaussian E).map fun x => (√(2 * κ))⁻¹ • x).real B) := by
  rw [setLIntegral_exp_neg_mul_sq_norm hκ hB, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The normalizations of Lebesgue measure and of the Gaussian measure on the exponential scale. -/
theorem rpow_mul_exp_mul_add_log {κ : ℝ} (hκ : 0 < κ) (n p : ℝ) :
    (π / κ) ^ (n / 2) * Real.exp (n * (p + (1 + Real.log (2 * κ)) / 2)) =
      Real.exp (n * (p + Real.log (2 * π * Real.exp 1) / 2)) := by
  have h1 := Real.log_div Real.pi_ne_zero hκ.ne'
  have h2 := Real.log_mul two_ne_zero hκ.ne'
  have h3 : Real.log (2 * π * Real.exp 1) = Real.log 2 + Real.log π + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul two_ne_zero Real.pi_ne_zero]
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 1
  linear_combination n / 2 * (h1 + h2 - h3)

/-- The dimension as a real number. -/
local notation "dim" => (finrank ℝ E : ℝ)

/-- The part of a set in a ball has finite volume. -/
theorem volume_inter_sq_norm_le_ne_top (C : Set E) (r : ℝ) :
    volume {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r} ≠ ∞ := by
  refine ((measure_mono (t := Metric.closedBall 0 √r) fun x hx => ?_).trans_lt
    measure_closedBall_lt_top).ne
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le hx.2

/-- **The volume in a ball is at most the Gaussian measure**, on the exponential scale. -/
theorem volume_real_inter_sq_norm_le_le_exp {κ p : ℝ} (hκ : 0 < κ) {C : Set E}
    (hC : MeasurableSet C) (h : ((stdGaussian E).map fun x => (√(2 * κ))⁻¹ • x).real C ≤
      Real.exp (dim * (p + (1 + Real.log (2 * κ)) / 2))) (r : ℝ) :
    volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim} ≤
      Real.exp (dim * (p + κ * r + Real.log (2 * π * Real.exp 1) / 2)) := by
  have hm : MeasurableSet {x : E | ‖x‖ ^ 2 ≤ r * dim} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 := measure_le_le_exp_mul_lintegral_exp_neg (μ := volume.restrict C)
    (f := fun x : E => ‖x‖ ^ 2) (by fun_prop) hκ.le (r * dim)
  rw [Measure.restrict_apply hm, inter_comm, setLIntegral_exp_neg_mul_sq_norm_eq_ofReal hκ hC,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans_eq ?_)
  rw [rpow_mul_exp_mul_add_log hκ, ← Real.exp_add]
  congr 1
  ring

/-- **The Gaussian measure is not much more than the volume in the best ball**, on the exponential
scale: a lower bound at the confinement `κ` gives one for the volume in some ball, with the weight
`exp (-κ' r)`, for every `κ' < κ`. -/
theorem exists_exp_lt_volume_real_inter_sq_norm_le {κ κ' p e : ℝ} (hd : 0 < finrank ℝ E)
    (hκ : 0 < κ) (hκκ : κ' < κ) (he : κ / (κ - κ') < Real.exp (dim * e)) {C : Set E}
    (hC : MeasurableSet C) (h : Real.exp (dim * (p + (1 + Real.log (2 * κ)) / 2)) ≤
      ((stdGaussian E).map fun x => (√(2 * κ))⁻¹ • x).real C) :
    ∃ r, 0 < r ∧ Real.exp (dim * (p - e + κ' * r + Real.log (2 * π * Real.exp 1) / 2)) <
      volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim} := by
  have hd0 : (0 : ℝ) < dim := by exact_mod_cast hd
  by_contra! hcon
  set c := Real.log (2 * π * Real.exp 1) / 2 with hc
  have h1 := lintegral_exp_neg_le_of_forall_measure_le (μ := volume.restrict C)
    (f := fun x : E => ‖x‖ ^ 2) (by fun_prop) (fun _ => sq_nonneg _) hκ hκκ
    (C := ENNReal.ofReal (Real.exp (dim * (p - e + c)))) fun r hr => by
      have h2 := hcon (r / dim) (by positivity)
      rw [div_mul_cancel₀ _ hd0.ne'] at h2
      have h3 : {x : E | ‖x‖ ^ 2 ≤ r} ∩ C = {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r} := inter_comm _ _
      rw [Measure.restrict_apply (measurableSet_le (by fun_prop) measurable_const), h3,
        ← ofReal_measureReal (volume_inter_sq_norm_le_ne_top C r),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
  have hκ' := div_pos hκ (sub_pos.2 hκκ)
  rw [setLIntegral_exp_neg_mul_sq_norm_eq_ofReal hκ hC, ← ENNReal.ofReal_mul hκ'.le,
    ENNReal.ofReal_le_ofReal_iff (mul_pos hκ' (Real.exp_pos _)).le] at h1
  refine lt_irrefl (Real.exp (dim * (p + c))) ?_
  calc Real.exp (dim * (p + c)) ≤ _ := (rpow_mul_exp_mul_add_log hκ dim p).symm.trans_le
        (mul_le_mul_of_nonneg_left h (by positivity))
    _ ≤ _ := h1
    _ < Real.exp (dim * e) * Real.exp (dim * (p - e + c)) :=
        mul_lt_mul_of_pos_right he (Real.exp_pos _)
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **A bound for the volume of a ball**: the ball of squared radius `r d` in dimension `d` has at
most the volume `(2 π e r) ^ (d / 2)`. -/
theorem volume_real_sq_norm_le_le_exp {r : ℝ} (hr : 0 < r) (C : Set E) :
    volume.real {x : E | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim} ≤
      Real.exp (dim * (Real.log r / 2 + Real.log (2 * π * Real.exp 1) / 2)) := by
  have h1 := volume_real_inter_sq_norm_le_le_exp (E := E) (κ := (2 * r)⁻¹)
    (p := -(1 + Real.log (2 * (2 * r)⁻¹)) / 2) (by positivity) MeasurableSet.univ (by
      rw [neg_div, neg_add_cancel, mul_zero, Real.exp_zero]
      have : IsProbabilityMeasure ((stdGaussian E).map fun x => (√(2 * (2 * r)⁻¹))⁻¹ • x) :=
        inferInstance
      exact measureReal_le_one) r
  have hsub : {x : E | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim} ⊆ {x | x ∈ univ ∧ ‖x‖ ^ 2 ≤ r * dim} :=
    fun x hx => ⟨mem_univ x, hx.2⟩
  refine (measureReal_mono hsub (volume_inter_sq_norm_le_ne_top _ _)).trans (h1.trans_eq ?_)
  have h2 : (2 : ℝ) * (2 * r)⁻¹ = r⁻¹ := by field_simp
  rw [h2, Real.log_inv]
  congr 2
  field_simp
  ring

end ProbabilityTheory
