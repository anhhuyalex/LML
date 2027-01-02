/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Powers of a Gaussian variable are in every `Lᵖ`

This is `TauCeti.memLp_eval_gaussianReal` for the polynomial `X ^ n`, stated without polynomials.

## Main results

* `ProbabilityTheory.memLp_pow_gaussianReal`: `x ^ n` is in `Lᵖ` of a Gaussian law for `p < ∞`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The function `x ^ n` is in `Lᵖ` of every real Gaussian law, for every finite `p`. -/
theorem memLp_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : ℝ ↦ x ^ n) p (gaussianReal m v) := by
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    TauCeti.memLp_eval_gaussianReal m v (Polynomial.X ^ n) hp

end ProbabilityTheory
