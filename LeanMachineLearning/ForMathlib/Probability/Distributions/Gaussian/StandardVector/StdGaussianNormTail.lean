/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianChiSqTails

/-!
# A lower bound for the upper tail of the norm of a Gaussian vector

Let `x` be a standard Gaussian vector of a real inner product space of dimension `n`. For `s ≥ 1`
the probability of `s n ≤ ‖x‖²` is at most `exp (-n (s - 1 - log s) / 2)`, by the Chernoff bound
`TauCeti.Probability.measureReal_ge_le_exp_of_mgf_le`. This file proves that the exponent is
optimal, with an explicit error term: the Gaussian law is compared with the Gaussian law of
variance `s (1 + η)`, under which the event has probability at least `1 / 2`.

## Main results

* `ProbabilityTheory.mul_map_inv_sqrt_smul_stdGaussian_le`: comparison of a standard Gaussian law
  with a wider one on a ball.
* `ProbabilityTheory.half_mul_exp_neg_le_measureReal_norm_sq`: the lower bound for the tail.
-/

public section

open MeasureTheory Module

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Comparison with a wider Gaussian law on a ball.** Let `0 < a ≤ 1`. On a measurable set `B`
where `‖x‖² ≤ R`, the standard Gaussian measure is at least
`a ^ (-n / 2) exp (-(1 - a) R / 2)` times the Gaussian measure of variance `1 / a`. -/
theorem mul_map_inv_sqrt_smul_stdGaussian_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {B : Set E}
    (hB : MeasurableSet B) (hR : ∀ x ∈ B, ‖x‖ ^ 2 ≤ R) :
    ENNReal.ofReal (a ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-((1 - a) * R / 2))) *
      (stdGaussian E).map (fun x => (Real.sqrt a)⁻¹ • x) B ≤ stdGaussian E B := by
  have h1 := map_inv_sqrt_smul_stdGaussian_eq_withDensity (E := E) one_pos
  simp only [Real.sqrt_one, inv_one, one_smul, Measure.map_id', one_mul] at h1
  conv_rhs => rw [h1]
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity ha, withDensity_apply _ hB,
    withDensity_apply _ hB, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' hB fun x hx => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : a ^ (-(finrank ℝ E : ℝ) / 2) * (a / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) =
      (1 / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg ha.le, ← Real.inv_rpow ha.le, ← Real.mul_rpow (by positivity)
      (by positivity)]
    congr 1
    field_simp
  rw [mul_mul_mul_comm, h2, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hR x hx) (sub_nonneg.2 ha1)
  linarith only [h3]

/-- **Lower bound for the upper tail of the norm.** Let `x` be a standard Gaussian vector in
dimension `n`, let `s ≥ 1` and `η > 0`. If `n² (η / (1 + η))⁴ ≥ 120`, then
`P (s n ≤ ‖x‖²) ≥ exp (-n ((s (1 + η) - 1) (1 + η) - log (s (1 + η))) / 2) / 2`. -/
theorem half_mul_exp_neg_le_measureReal_norm_sq [Nontrivial E] {s η : ℝ} (hs : 1 ≤ s)
    (hη : 0 < η) (hn : 120 ≤ (η / (1 + η)) ^ 4 * (finrank ℝ E : ℝ) ^ 2) :
    1 / 2 * Real.exp (-(finrank ℝ E * ((s * (1 + η) - 1) * (1 + η) -
        Real.log (s * (1 + η))) / 2)) ≤
      (stdGaussian E).real {x | s * finrank ℝ E ≤ ‖x‖ ^ 2} := by
  set n : ℝ := (finrank ℝ E : ℝ) with hnE
  have hn0 : 0 < n := by rw [hnE]; exact_mod_cast finrank_pos
  set v : ℝ := s * (1 + η) with hv
  have hv0 : 0 < v := by positivity
  have hv1 : 1 ≤ v := by nlinarith only [hs, hη, hv]
  set B : Set E := {x | s * n ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ v * (1 + η) * n} with hB
  have hm : Measurable fun x : E => ‖x‖ ^ 2 := by fun_prop
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have h1 := mul_map_inv_sqrt_smul_stdGaussian_le (inv_pos.2 hv0) (inv_le_one_of_one_le₀ hv1) hBm
    fun x hx => hx.2
  -- under the wider law the set has mass at least one half
  have h2 : 1 / 2 ≤ ((stdGaussian E).map fun x => (Real.sqrt v⁻¹)⁻¹ • x).real B := by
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
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
          inv_inv]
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
  have h9 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h9
  refine le_trans ?_ (h9.trans (measureReal_mono fun x hx => hx.1))
  rw [mul_comm]
  refine mul_le_mul (le_of_eq ?_) h2 (by norm_num) (by positivity)
  rw [Real.inv_rpow hv0.le, neg_div, Real.rpow_neg hv0.le, inv_inv, Real.rpow_def_of_pos hv0,
    ← Real.exp_add]
  congr 1
  field_simp
  ring

end ProbabilityTheory
