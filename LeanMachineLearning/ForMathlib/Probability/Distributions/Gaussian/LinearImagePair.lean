/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear images of a pair of independent standard Gaussians

## Main results

* `ProbabilityTheory.map_prod_gaussianReal_linear_eq_multivariateGaussian`: the law of
  `(a U + b V, c U + d V)` is the centered Gaussian with covariance `A Aᵀ`.

## References

This is the linear transformation formula for Gaussian vectors, read on `ℝ × ℝ`; the correlation
matrix case is `TauCeti.Probability.map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2`.
-/

@[expose] public section

open MeasureTheory Matrix WithLp

namespace ProbabilityTheory

/-- For independent standard Gaussians `U`, `V`, the pair `(a U + b V, c U + d V)` is a centered
Gaussian vector with variances `a² + b²`, `c² + d²` and covariance `a c + b d`. -/
theorem map_prod_gaussianReal_linear_eq_multivariateGaussian (a b c d : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => !₂[a * p.1 + b * p.2, c * p.1 + d * p.2]) =
      multivariateGaussian 0
        !![a ^ 2 + b ^ 2, a * c + b * d; a * c + b * d, c ^ 2 + d ^ 2] := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
    !![a, b; c, d] 0
  have hmul : !![a, b; c, d] * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (!![a, b; c, d])ᵀ =
      !![a ^ 2 + b ^ 2, a * c + b * d; a * c + b * d, c ^ 2 + d ^ 2] := by
    have htr : (!![a, b; c, d])ᵀ = !![a, c; b, d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.mul_one, htr, Matrix.mul_fin_two]
    ring_nf
  rw [multivariateGaussian_zero_one, hmul] at h
  rw [← map_pi_eq_stdGaussian, ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (MeasurableEquiv.finTwoArrow.symm.measurable)] at h
  convert h using 2
  · ext p i
    fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · simp

end ProbabilityTheory
