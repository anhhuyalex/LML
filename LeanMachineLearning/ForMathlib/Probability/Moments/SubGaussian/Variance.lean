/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# The variance of a sub-Gaussian random variable

A random variable that is sub-Gaussian about its mean has variance at most its variance proxy.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.variance_le`: the bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 3.1(a).
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- A random variable that is sub-Gaussian about its mean has variance at most its variance
proxy. -/
theorem HasSubgaussianMGF.variance_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun ω => X ω - ∫ ω', X ω' ∂P) c P) :
    Var[X; P] ≤ c := by
  have hX : AEMeasurable X P := by simpa using h.aemeasurable.add_const (∫ ω', X ω' ∂P)
  rw [variance_eq_integral hX]
  exact h.integral_sq_le

end ProbabilityTheory
