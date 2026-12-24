/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The error function and the Gaussian distribution functions are real analytic

The complex error function is entire, and it extends the real one. So the real error function is
analytic on the whole line, and with it every distribution function of a nondegenerate Gaussian law.

## Main results

* `Real.analyticOnNhd_erf`: the error function is analytic on `ℝ`.
* `ProbabilityTheory.analyticOnNhd_cdf_gaussianReal`: the distribution function of a Gaussian law of
  nonzero variance is analytic on `ℝ`.
-/

public section

open Set
open scoped NNReal

/-- The error function is analytic on the whole real line. -/
theorem Real.analyticOnNhd_erf : AnalyticOnNhd ℝ TauCeti.Real.erf univ := by
  intro x _
  have h := (TauCeti.Complex.differentiable_erf.analyticAt (x : ℂ)).re_ofReal
  simpa only [TauCeti.Complex.erf_ofReal, Complex.ofReal_re] using h

namespace ProbabilityTheory

/-- The distribution function of a Gaussian law of nonzero variance is analytic on the whole real
line. -/
theorem analyticOnNhd_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    AnalyticOnNhd ℝ (cdf (gaussianReal m v)) univ := by
  intro x _
  have h : AnalyticAt ℝ (fun y : ℝ => TauCeti.Real.erf ((y - m) / √(2 * (v : ℝ)))) x :=
    (Real.analyticOnNhd_erf _ (mem_univ _)).fun_comp
      (f := fun y : ℝ => (y - m) / √(2 * (v : ℝ))) (by fun_prop)
  rw [funext (TauCeti.Probability.cdf_gaussianReal_eq m hv)]
  exact (analyticAt_const.add h).div_const

end ProbabilityTheory
