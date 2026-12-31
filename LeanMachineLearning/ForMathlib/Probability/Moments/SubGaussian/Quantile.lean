/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Quantile.Median
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Quantiles of sub-Gaussian variables

The Chernoff bound limits the upper quantiles of a sub-Gaussian variable: an event `ε ≤ X` of
probability at least `p` needs `ε ≤ √(2 c log (1 / p))`. For `p = 1 / 2` this compares the mean and
the medians of a variable that is sub-Gaussian about its mean.

## Main results

* `Real.le_sqrt_two_mul_log_of_le_mul_exp`: the inversion of a Gaussian tail bound.
* `ProbabilityTheory.HasSubgaussianMGF.le_sqrt_of_le_measureReal`: the bound of the quantiles.
* `ProbabilityTheory.HasSubgaussianMGF.abs_sub_le_of_isMedian`: a sub-Gaussian variable about a
  point `a` has its medians within `√(2 c log 2)` of `a`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.18 (b).
-/

open Filter MeasureTheory Real Set
open scoped NNReal Topology

public section

/-- The inversion of a Gaussian tail bound: if `p ≤ C exp (-ε² / (2 c))` with `p > 0`, then
`ε ≤ √(2 c log (C / p))`. -/
theorem Real.le_sqrt_two_mul_log_of_le_mul_exp {c p C ε : ℝ} (hc : 0 < c) (hp : 0 < p)
    (h : p ≤ C * exp (-ε ^ 2 / (2 * c))) : ε ≤ √(2 * c * log (C / p)) := by
  have hC : 0 < C := pos_of_mul_pos_left (hp.trans_le h) (exp_pos _).le
  refine le_sqrt_of_sq_le ((div_le_iff₀' (by positivity)).1 ?_)
  rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hp]
  rw [neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at h
  linarith

namespace ProbabilityTheory.HasSubgaussianMGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- **Quantiles of a sub-Gaussian variable:** if `X ≥ ε` with probability at least `p > 0`, then
`ε ≤ √(2 c log (1 / p))`. -/
theorem le_sqrt_of_le_measureReal (h : HasSubgaussianMGF X c μ) {ε p : ℝ} (hp : 0 < p)
    (hε : p ≤ μ.real {ω | ε ≤ X ω}) : ε ≤ √(2 * c * log p⁻¹) := by
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact hε0.trans (sqrt_nonneg _)
  -- Let the variance proxy `c + d` with `d > 0` tend to `c`.
  have hlim : Tendsto (fun d : ℝ≥0 ↦ √(2 * (c + d) * log p⁻¹)) (𝓝[>] 0)
      (𝓝 √(2 * (c + (0 : ℝ≥0)) * log p⁻¹)) :=
    (Continuous.tendsto (by fun_prop) (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
  rw [NNReal.coe_zero, add_zero] at hlim
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun d (hd : 0 < d) ↦ ?_)
  have h1 := hε.trans ((h.mono (le_add_of_nonneg_right hd.le)).measure_ge_le hε0.le)
  simpa only [NNReal.coe_add, one_div] using
    Real.le_sqrt_two_mul_log_of_le_mul_exp (C := 1) (by positivity) hp (by rwa [one_mul])

/-- **Mean and median:** if `X - a` is sub-Gaussian, then every median of `X` is within
`√(2 c log 2)` of `a`. For `a = E X` this compares the mean with the medians. -/
theorem abs_sub_le_of_isMedian {a m : ℝ} (h : HasSubgaussianMGF (fun ω ↦ X ω - a) c μ)
    (hm : (μ.map X).IsMedian m) : |a - m| ≤ √(2 * c * log 2) := by
  have hX : AEMeasurable X μ := by simpa using h.aemeasurable.add_const a
  obtain ⟨h1, h2⟩ := Measure.isMedian_iff.1 hm
  rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Iic] at h1
  rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Ici] at h2
  simp only [preimage, mem_Iic, mem_Ici] at h1 h2
  refine abs_le'.2 ⟨?_, ?_⟩
  · simpa using h.neg.le_sqrt_of_le_measureReal (ε := a - m) (p := 2⁻¹) (by norm_num)
      (by simpa only [Pi.neg_apply, neg_sub, sub_le_sub_iff_left] using h1)
  · simpa using h.le_sqrt_of_le_measureReal (ε := m - a) (p := 2⁻¹) (by norm_num)
      (by simpa only [sub_le_sub_iff_right] using h2)

end ProbabilityTheory.HasSubgaussianMGF
