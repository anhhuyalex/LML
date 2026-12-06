/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Deviation

/-!
# Bounds from the maximal density of a real Gaussian

* `ProbabilityTheory.gaussianPDFReal_le_inv_sqrt`: the density of `N(m, v)` is at most
  `(2 π v)^(-1/2)`;
* `ProbabilityTheory.gaussianReal_le_smul_volume`: hence `N(m, v) ≤ (2 π v)^(-1/2) • volume`;
* `ProbabilityTheory.abs_gaussianReal_real_Ici_sub_le`: hence the upper tails
  `t ↦ ℙ (ξ ≥ t)` are Lipschitz with constant `(2 π v)^(-1/2)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- The density of a real Gaussian is at most its value at the mean. -/
theorem gaussianPDFReal_le_inv_sqrt (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- A nondegenerate real Gaussian is dominated by a constant multiple of Lebesgue measure. -/
theorem gaussianReal_le_smul_volume (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v ≤ (Real.sqrt (2 * Real.pi * v))⁻¹.toNNReal • volume := by
  rw [gaussianReal_of_var_ne_zero m hv]
  refine (withDensity_mono (g := fun _ => ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))⁻¹)
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_inv_sqrt m v x)
  · rw [withDensity_const]
    rfl

/-- Upper tails of a nondegenerate real Gaussian are Lipschitz with the maximal density. -/
theorem abs_gaussianReal_real_Ici_sub_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s t : ℝ) :
    |(gaussianReal m v).real (Ici s) - (gaussianReal m v).real (Ici t)| ≤
      (Real.sqrt (2 * Real.pi * v))⁻¹ * |s - t| := by
  have h := abs_measureReal_Ici_sub_le (gaussianReal_le_smul_volume m hv) s t
  rwa [Real.coe_toNNReal _ (inv_nonneg.2 (Real.sqrt_nonneg _))] at h

end ProbabilityTheory
