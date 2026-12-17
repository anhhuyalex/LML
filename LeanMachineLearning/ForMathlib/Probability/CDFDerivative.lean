/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of and with the distribution function of a real law

* `ProbabilityTheory.hasDerivAt_cdf_gaussianReal`: the derivative of the distribution function of a
  nondegenerate real Gaussian is its density.
* `ProbabilityTheory.hasDerivAt_integral_abs_add`: for a law without atoms, the derivative of
  `m ↦ 𝔼 |h + m|` is `1 - 2 ℙ (h ≤ -m)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- The distribution function of `N(μ, v)` with `v > 0` has the Gaussian density as derivative. -/
theorem hasDerivAt_cdf_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal μ v)) (gaussianPDFReal μ v x) x := by
  have hi := integrable_gaussianPDFReal μ v
  have h : ∀ y, cdf (gaussianReal μ v) y =
      (∫ t in Iic x, gaussianPDFReal μ v t) + ∫ t in x..y, gaussianPDFReal μ v t := fun y => by
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, cdf_eq_real,
      measureReal_def, gaussianReal_apply_eq_integral μ hv, ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Iic fun t _ => gaussianPDFReal_nonneg μ v t)]
    ring
  have hc : Continuous (gaussianPDFReal μ v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  rw [funext h]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt).const_add _

/-- The derivative of `m ↦ 𝔼 |h + m|` for a law of `h` without atoms. -/
theorem hasDerivAt_integral_abs_add {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : Integrable id μ) (m : ℝ) :
    HasDerivAt (fun m => ∫ h, |h + m| ∂μ) (1 - 2 * cdf μ (-m)) m := by
  have hi : Integrable ((Iic (-m)).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h1 : ∫ h, (1 - 2 * (Iic (-m)).indicator 1 h) ∂μ = 1 - 2 * cdf μ (-m) := by
    rw [integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
      integral_indicator_one measurableSet_Iic, cdf_eq_real]
    simp
  rw [← h1]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun m h => |h + m|)
    (bound := fun _ => 1) (s := univ) Filter.univ_mem (.of_forall fun x => by fun_prop)
    (hμ.add (integrable_const m)).abs ((integrable_const 1).sub (hi.const_mul 2)).1
    (ae_of_all _ fun h => (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith)
    (integrable_const _) ?_).2
  · simpa [Real.dist_eq] using abs_abs_sub_abs_le (h + x) (h + y)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := μ) (-m))] with h hh
    have hne : h + m ≠ 0 := fun h0 => hh (eq_neg_of_add_eq_zero_left h0)
    refine ((hasDerivAt_abs hne).comp_const_add h m).congr_deriv ?_
    rcases lt_or_gt_of_ne hne with h2 | h2
    · simp [h2, show h ≤ -m by linarith]
      norm_num
    · simp [h2, show ¬ h ≤ -m by linarith]

end ProbabilityTheory
