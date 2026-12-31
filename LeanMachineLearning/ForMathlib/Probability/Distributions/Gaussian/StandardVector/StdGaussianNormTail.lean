/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianChiSqTails
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# A lower bound for the upper tail of the norm of a Gaussian vector

Let `x` be a standard Gaussian vector of a real inner product space of dimension `n`. For `s ≥ 1`
the probability of `s n ≤ ‖x‖²` is at most `exp (-n (s - 1 - log s) / 2)`, by the Chernoff bound
`TauCeti.Probability.measureReal_ge_le_exp_of_mgf_le`. This file proves that the exponent is
optimal, with an explicit error term: the Gaussian law is compared with the Gaussian law of
variance `s (1 + η)`, under which the event has probability at least `1 / 2`.

## Main results

* `ProbabilityTheory.half_mul_exp_neg_le_measureReal_norm_sq`: the lower bound for the tail.
-/

public section

open MeasureTheory Module

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A space with a positive lower bound for a multiple of the square of its dimension is not
trivial. -/
private theorem nontrivial_of_le_mul_finrank_sq [Module ℝ E] {c : ℝ}
    (h : 120 ≤ c * (finrank ℝ E : ℝ) ^ 2) : Nontrivial E := by
  by_contra hE
  rw [not_nontrivial_iff_subsingleton] at hE
  norm_num [finrank_zero_of_subsingleton] at h

/-- Under the Gaussian law with covariance `s (1 + η) I`, the squared norm lies between `s n` and
`s (1 + η)² n` with probability at least one half, when the dimension `n` is large. -/
private theorem half_le_measureReal_map_inv_sqrt_smul {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) (hn : 120 ≤ (η / (1 + η)) ^ 4 * (finrank ℝ E : ℝ) ^ 2) :
    1 / 2 ≤ ((stdGaussian E).map fun x => (Real.sqrt (s * (1 + η))⁻¹)⁻¹ • x).real
      {x | s * finrank ℝ E ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ s * (1 + η) * (1 + η) * finrank ℝ E} := by
  have hE : Nontrivial E := nontrivial_of_le_mul_finrank_sq hn
  set n : ℝ := (finrank ℝ E : ℝ) with hnE
  have hn0 : 0 < n := by rw [hnE]; exact_mod_cast finrank_pos
  set v : ℝ := s * (1 + η) with hv
  have hv0 : 0 < v := by positivity
  set B : Set E := {x | s * n ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ v * (1 + η) * n} with hB
  have hm : Measurable fun x : E => ‖x‖ ^ 2 := by fun_prop
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  rw [map_measureReal_apply (by fun_prop) hBm]
  have h3 := measureReal_norm_sq_sub_ge_le (E := E) (ε := η / (1 + η)) (by positivity)
  have h4 : 60 / ((η / (1 + η)) ^ 4 * n ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn]
  have h5 : {x : E | η / (1 + η) * n ≤ |‖x‖ ^ 2 - n|}ᶜ ⊆
      (fun x : E => (Real.sqrt v⁻¹)⁻¹ • x) ⁻¹' B := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, abs_lt] at hx
    have h6 : ‖(Real.sqrt v⁻¹)⁻¹ • x‖ ^ 2 = v * ‖x‖ ^ 2 := by
      have h : (Real.sqrt v⁻¹)⁻¹ ^ 2 = v := by
        rw [inv_pow, Real.sq_sqrt (by positivity), inv_inv]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, h]
    have h7 : v * (n - η / (1 + η) * n) = s * n := by rw [hv]; field_simp; ring
    have h8 : n + η / (1 + η) * n ≤ (1 + η) * n := by
      have : η / (1 + η) ≤ η := div_le_self hη.le (by linarith only [hη])
      nlinarith only [this, hn0]
    simp only [hB, Set.mem_preimage, Set.mem_ofPred_eq, h6]
    constructor
    · have := mul_le_mul_of_nonneg_left
        (show n - η / (1 + η) * n ≤ ‖x‖ ^ 2 by linarith only [hx.1]) hv0.le
      exact h7.symm.trans_le this
    · have := mul_le_mul_of_nonneg_left
        (show ‖x‖ ^ 2 ≤ (1 + η) * n by linarith only [hx.2, h8]) hv0.le
      exact this.trans_eq (mul_assoc _ _ _).symm
  refine le_trans ?_ (measureReal_mono h5)
  rw [probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop))]
  linarith only [h3.trans h4]

/-- **Lower bound for the upper tail of the norm.** Let `x` be a standard Gaussian vector in
dimension `n`, let `s ≥ 1` and `η > 0`. If `n² (η / (1 + η))⁴ ≥ 120`, then
`P (s n ≤ ‖x‖²) ≥ exp (-n ((s (1 + η) - 1) (1 + η) - log (s (1 + η))) / 2) / 2`. -/
theorem half_mul_exp_neg_le_measureReal_norm_sq {s η : ℝ} (hs : 1 ≤ s)
    (hη : 0 < η) (hn : 120 ≤ (η / (1 + η)) ^ 4 * (finrank ℝ E : ℝ) ^ 2) :
    1 / 2 * Real.exp (-(finrank ℝ E * ((s * (1 + η) - 1) * (1 + η) -
        Real.log (s * (1 + η))) / 2)) ≤
      (stdGaussian E).real {x | s * finrank ℝ E ≤ ‖x‖ ^ 2} := by
  have hE : Nontrivial E := nontrivial_of_le_mul_finrank_sq hn
  set n : ℝ := (finrank ℝ E : ℝ) with hnE
  have hn0 : 0 < n := by rw [hnE]; exact_mod_cast finrank_pos
  set v : ℝ := s * (1 + η) with hv
  have hv0 : 0 < v := by positivity
  have hv1 : 1 ≤ v := by nlinarith only [hs, hη, hv]
  set B : Set E := {x | s * n ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ v * (1 + η) * n} with hB
  have hm : Measurable fun x : E => ‖x‖ ^ 2 := by fun_prop
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have h1 := measureReal_map_inv_sqrt_smul_stdGaussian_le_mul (inv_pos.2 hv0) one_pos hBm
    (R := (v⁻¹ - 1) * (v * (1 + η) * n)) fun x hx =>
      mul_le_mul_of_nonpos_left hx.2 (sub_nonpos.2 (inv_le_one_of_one_le₀ hv1))
  have h2 := half_le_measureReal_map_inv_sqrt_smul (zero_lt_one.trans_le hs) hη hn
  have h9 : (v⁻¹ / 1) ^ (n / 2) * Real.exp (-((v⁻¹ - 1) * (v * (1 + η) * n) / 2)) =
      Real.exp (n * ((v - 1) * (1 + η) - Real.log v) / 2) := by
    rw [div_one, Real.rpow_def_of_pos (inv_pos.2 hv0), Real.log_inv, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h9] at h1
  simp only [Real.sqrt_one, inv_one, one_smul, Measure.map_id'] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (h2.trans h1).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => hx.1) (Real.exp_pos _).le)

end ProbabilityTheory
