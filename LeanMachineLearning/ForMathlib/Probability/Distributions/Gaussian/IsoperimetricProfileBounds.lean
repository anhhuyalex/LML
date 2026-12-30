/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IsoperimetricProfileTwoPoint
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import TauCeti.Probability.Distributions.Gaussian.HazardSquare

/-!
# The Gaussian isoperimetric function near zero

The Gaussian isoperimetric function `I = φ ∘ Φ⁻¹` is comparable to `x √(log (1 / x))`. The upper
bound `I x ≤ x √(2 log (1 / x))` on `[0, 1]` is the case `f = 1_{1}` of the two-point inequality of
Tillich and Zémor. The lower bound `x √(log (1 / x) / 2) ≤ I x` on `[0, 1 / 2]` follows from the
monotonicity of `h ^ 2 - t ^ 2`, where `h` is the hazard function of the Gaussian law. The two
bounds give `I x / (x √(2 log (1 / x))) → 1` as `x → 0`.

## Main results

* `TauCeti.Probability.gaussianIsoperimetricProfile_le_mul_sqrt`: the upper bound.
* `TauCeti.Probability.mul_sqrt_le_gaussianIsoperimetricProfile`: the lower bound.
* `TauCeti.Probability.tendsto_gaussianIsoperimetricProfile_div_mul_sqrt`: the limit at zero.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 10.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace TauCeti.Probability

variable {x : ℝ}

/-- **The upper bound of the Gaussian isoperimetric function** (Boucheron, Lugosi and Massart,
Lemma 10.3), on the whole interval `[0, 1]`. -/
theorem gaussianIsoperimetricProfile_le_mul_sqrt (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    gaussianIsoperimetricProfile x ≤ x * √(2 * log (1 / x)) := by
  simpa using gaussianIsoperimetricProfile_mul_add_one_sub_mul_le h0 h1
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)

/-- The square of the quantile is at most `(I x / x) ^ 2 - 2 / π`, for `x ≤ 1 / 2`. -/
private theorem sq_quantile_add_le (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    MeasureTheory.Measure.quantile (gaussianReal 0 1) x ^ 2 + 2 / π ≤
      (gaussianIsoperimetricProfile x / x) ^ 2 := by
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
  obtain ⟨t, ht⟩ : ∃ t, t = -MeasureTheory.Measure.quantile (gaussianReal 0 1) x := ⟨_, rfl⟩
  have hcdf : cdf (gaussianReal 0 1) (-t) = x := by
    rw [ht, neg_neg, cdf_quantile_gaussianReal 0 one_ne_zero hx]
  have hhalf := cdf_gaussianReal_zero_one_neg 0
  rw [neg_zero] at hhalf
  have ht0 : 0 ≤ t := by
    by_contra! h
    have := strictMono_cdf_gaussianReal 0 one_ne_zero (neg_pos.2 h)
    linarith
  have hI : gaussianPDFReal 0 1 t = gaussianIsoperimetricProfile x := by
    rw [← hcdf, gaussianIsoperimetricProfile_cdf, gaussianPDFReal_zero_neg]
  have hh : gaussianHazard t = gaussianIsoperimetricProfile x / x := by
    rw [gaussianHazard_def, ← cdf_gaussianReal_zero_one_neg, hcdf, hI]
  have h := strictMono_gaussianHazard_sq_sub_sq.monotone ht0
  simp only [gaussianHazard_zero, inv_pow, sq_sqrt (div_pos pi_pos two_pos).le, inv_div] at h
  rw [← hh, ← neg_sq, ← ht]
  linarith

/-- The logarithm of `1 / x` in terms of `I x / x` and the quantile. -/
private theorem two_mul_log_one_div_eq (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * log (1 / x) = log ((gaussianIsoperimetricProfile x / x) ^ 2) +
      MeasureTheory.Measure.quantile (gaussianReal 0 1) x ^ 2 + log (2 * π) := by
  have hI := gaussianIsoperimetricProfile_pos_iff.2 hx
  have h1 : log (√(2 * π) * gaussianIsoperimetricProfile x) =
      log (2 * π) / 2 + log (gaussianIsoperimetricProfile x) := by
    rw [log_mul (by positivity) hI.ne', log_sqrt (by positivity)]
  rw [sq_quantile_gaussianReal_eq_neg_two_mul_log hx, h1, log_pow, log_div hI.ne' hx.1.ne']
  simp only [one_div, log_inv]
  push_cast
  ring

/-- **The lower bound of the Gaussian isoperimetric function** (Boucheron, Lugosi and Massart,
Lemma 10.3). -/
theorem mul_sqrt_le_gaussianIsoperimetricProfile (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    x * √(1 / 2 * log (1 / x)) ≤ gaussianIsoperimetricProfile x := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hI := div_pos (gaussianIsoperimetricProfile_pos_iff.2 hx) h0
  have hq := sq_quantile_add_le h0 h1
  have hl := two_mul_log_one_div_eq hx
  have hy := log_le_sub_one_of_pos (pow_pos hI 2)
  have hpi := log_le_sub_one_of_pos (show 0 < 2 * π / 4 by positivity)
  rw [log_div (by positivity) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at hpi
  push_cast at hpi
  have h2 : 6 / 3.15 ≤ 6 / π := div_le_div_of_nonneg_left (by norm_num) pi_pos pi_lt_d2.le
  have h3 : 6 / π = 3 * (2 / π) := by ring
  have h4 := log_le_sub_one_of_pos (zero_lt_two (α := ℝ))
  norm_num at h2
  rw [mul_comm, ← le_div_iff₀ h0]
  refine sqrt_le_iff.2 ⟨hI.le, ?_⟩
  linarith [pi_lt_d2, sq_nonneg (MeasureTheory.Measure.quantile (gaussianReal 0 1) x)]

/-- **The Gaussian isoperimetric function at zero** (Boucheron, Lugosi and Massart, Lemma 10.3):
`I x / (x √(2 log (1 / x)))` tends to `1` as `x` decreases to `0`. -/
theorem tendsto_gaussianIsoperimetricProfile_div_mul_sqrt :
    Tendsto (fun x => gaussianIsoperimetricProfile x / (x * √(2 * log (1 / x)))) (𝓝[>] 0)
      (𝓝 1) := by
  set y : ℝ → ℝ := fun x => (gaussianIsoperimetricProfile x / x) ^ 2
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 / 2 := Ioo_mem_nhdsGT (by norm_num)
  have hlog : Tendsto (fun x : ℝ => log (1 / x)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hy : Tendsto y (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (hlog.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hev] with x hx
    have h := mul_sqrt_le_gaussianIsoperimetricProfile hx.1.le hx.2.le
    rw [mul_comm, ← le_div_iff₀ hx.1] at h
    exact (sqrt_le_iff.1 h).2
  have hlim : Tendsto (fun z : ℝ => √((1 + log z / z + log (2 * π) / z)⁻¹)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ => log z / z) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun z : ℝ => log (2 * π) / z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((h1.const_add 1).add h2).inv₀ (by norm_num)).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim.comp hy) tendsto_const_nhds ?_ ?_
  · filter_upwards [hev, hlog.eventually_gt_atTop 0] with x hx hL
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith⟩
    have hI := div_pos (gaussianIsoperimetricProfile_pos_iff.2 hx1) hx.1
    have hy0 : 0 < y x := pow_pos hI 2
    have hle : 2 * log (1 / x) ≤ y x * (1 + log (y x) / y x + log (2 * π) / y x) := by
      have h := two_mul_log_one_div_eq hx1
      have hq := sq_quantile_add_le hx.1 hx.2.le
      have hp : 0 < 2 / π := by positivity
      have e : y x * (1 + log (y x) / y x + log (2 * π) / y x) =
          y x + log (y x) + log (2 * π) := by field_simp
      rw [e]
      linarith
    have hc : 0 < 1 + log (y x) / y x + log (2 * π) / y x :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hle) hy0.le
    rw [Function.comp_apply, ← div_div, ← sqrt_sq hI.le, ← sqrt_div (sq_nonneg _)]
    refine sqrt_le_sqrt ?_
    rw [inv_eq_one_div, div_le_div_iff₀ hc (by positivity), one_mul]
    exact hle
  · filter_upwards [hev, hlog.eventually_gt_atTop 0] with x hx hL
    exact (div_le_one (mul_pos hx.1 (sqrt_pos.2 (by positivity)))).2
      (gaussianIsoperimetricProfile_le_mul_sqrt hx.1.le (by linarith))

end TauCeti.Probability
