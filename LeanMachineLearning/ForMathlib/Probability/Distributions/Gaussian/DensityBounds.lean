/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.SmallBall
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Deviation

/-!
# Bounds from the maximal density of a real Gaussian

* `ProbabilityTheory.gaussianReal_le_smul_volume`: `N(m, v) ≤ (2 π v)^(-1/2) • volume`, since the
  density is at most `(2 π v)^(-1/2)` (`TauCeti.Probability.gaussianPDFReal_le`);
* `ProbabilityTheory.abs_gaussianReal_real_Ici_sub_le`: hence the upper tails
  `t ↦ ℙ (ξ ≥ t)` are Lipschitz with constant `(2 π v)^(-1/2)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- A nondegenerate real Gaussian is dominated by a constant multiple of Lebesgue measure. -/
theorem gaussianReal_le_smul_volume (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v ≤ (Real.sqrt (2 * Real.pi * v))⁻¹.toNNReal • volume :=
  Measure.le_iff.2 fun s _ => TauCeti.Probability.gaussianReal_apply_le m hv s

/-- Upper tails of a nondegenerate real Gaussian are Lipschitz with the maximal density. -/
theorem abs_gaussianReal_real_Ici_sub_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s t : ℝ) :
    |(gaussianReal m v).real (Ici s) - (gaussianReal m v).real (Ici t)| ≤
      (Real.sqrt (2 * Real.pi * v))⁻¹ * |s - t| := by
  have h := abs_measureReal_Ici_sub_le (gaussianReal_le_smul_volume m hv) s t
  rwa [Real.coe_toNNReal _ (inv_nonneg.2 (Real.sqrt_nonneg _))] at h

end ProbabilityTheory
