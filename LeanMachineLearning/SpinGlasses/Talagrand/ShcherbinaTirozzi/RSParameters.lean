/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothing

/-!
# The Shcherbina--Tirozzi model: the replica-symmetric parameters (3.69)

Talagrand, *Spin Glasses*, Vol. I, Eq. (3.69): for a potential `u`, a load `α`, an overlap `q`
and a smoothing scale `c` (the book takes `c = √(ρ - q)`), the parameters `r` and `r̄` are
Gaussian averages of the first two tilted moments of the derivatives of `u`. They appear in
most statements about the replica-symmetric equations, so they are named here.

## Main declarations

* `SpinGlasses.shcherbinaTirozziR`: `r = α 𝔼 V(z √q)²`, `V = 𝔼[u' e^u] / 𝔼 e^u`.
* `SpinGlasses.shcherbinaTirozziRBar`: `r̄ = α 𝔼 W(z √q)`, `W = 𝔼[(u'' + u'²) e^u] / 𝔼 e^u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The parameter `r` of (3.69), at smoothing scale `c`. -/
noncomputable def shcherbinaTirozziR (u : ℝ → ℝ) (α q c : ℝ) : ℝ :=
  α * ∫ z, ((∫ ξ, deriv u (Real.sqrt q * z + c * ξ) *
        Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) /
      ∫ ξ, Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) ^ 2 ∂(gaussianReal 0 1)

/-- The parameter `r̄` of (3.69), at smoothing scale `c`. -/
noncomputable def shcherbinaTirozziRBar (u : ℝ → ℝ) (α q c : ℝ) : ℝ :=
  α * ∫ z, (∫ ξ, (deriv (deriv u) (Real.sqrt q * z + c * ξ) +
          deriv u (Real.sqrt q * z + c * ξ) ^ 2) *
        Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) /
      (∫ ξ, Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)

end SpinGlasses
