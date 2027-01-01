/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The best constant in the Gaussian tail bound

Tau Ceti has the bound `P (Z ≥ t) ≤ exp (-t² / 2) / 2` for a standard Gaussian variable `Z` and
`t ≥ 0`. The constant `1 / 2` is the best one, because of the limit `t → 0`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.7.
-/

public section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

/-- **The best constant in the Gaussian tail bound**: the supremum of `P (Z ≥ t) exp (t² / (2 v))`
over `t > 0` is `1 / 2` for a centered Gaussian variable `Z` with variance `v > 0`. -/
theorem isLUB_measureReal_gaussianReal_mul_exp {v : ℝ≥0} (hv : v ≠ 0) :
    IsLUB ((fun t ↦ (gaussianReal 0 v).real (Ici t) * exp (t ^ 2 / (2 * v))) '' Ioi 0) (1 / 2) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have htail (t : ℝ) : (gaussianReal 0 v).real (Ici t) = 1 - cdf (gaussianReal 0 v) t := by
    rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic (a := t)), ← compl_Iio,
      probReal_compl_eq_one_sub measurableSet_Iio]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h := one_sub_cdf_gaussianReal_le_exp_div_two (div_nonneg (mem_Ioi.1 ht).le (sqrt_nonneg v))
    simp only [htail, cdf_gaussianReal_eq_cdf_zero_one 0 hv, sub_zero]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    have h0 : -(t / √v) ^ 2 / 2 + t ^ 2 / (2 * v) = 0 := by
      rw [div_pow, sq_sqrt hv0.le]
      ring
    rw [div_mul_eq_mul_div, ← exp_add, h0, exp_zero]
  · have h1 : Tendsto (fun t ↦ (gaussianReal 0 v).real (Ici t) * exp (t ^ 2 / (2 * v))) (𝓝[>] 0)
        (𝓝 ((1 - cdf (gaussianReal 0 v) 0) * exp (0 ^ 2 / (2 * v)))) := by
      simp only [htail]
      refine (tendsto_const_nhds.sub (((cdf (gaussianReal 0 v)).right_continuous 0).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))).mul ?_
      exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [cdf_gaussianReal_self 0 hv] at h1
    refine (le_of_eq (by norm_num)).trans (le_of_tendsto h1 ?_)
    exact eventually_mem_nhdsWithin.mono fun t ht ↦ hc (mem_image_of_mem _ ht)

end ProbabilityTheory
