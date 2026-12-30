/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Independent standard Gaussian coordinates

Moments of the product `Measure.pi (fun _ => gaussianReal 0 1)`. That the product of centred
Gaussians with variance `v` is the image of the standard Gaussian of `EuclideanSpace ℝ κ` under the
scaling `x ↦ √v • x` is Tau Ceti's `TauCeti.Probability.map_toLp_pi_gaussianReal_zero`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ]

/-- **The covariance of i.i.d. standard Gaussian coordinates is the identity:**
`𝔼[ω k ω l] = 1` if `k = l` and `0` otherwise. -/
theorem integral_pi_gaussianReal_coord_mul [DecidableEq κ] (k l : κ) :
    ∫ ω : κ → ℝ, ω k * ω l ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst h
    have := integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => x * x) (by fun_prop)
    simp only [ite_true]
    rw [this]
    simpa [sq] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · have := TauCeti.integral_comp_eval_mul_comp_eval (fun _ : κ => gaussianReal 0 1) (i := l)
      (j := k) h (fun x : ℝ => x) (fun x : ℝ => x)
    simpa [h] using this

/-- The coordinates of i.i.d. standard Gaussians are centered. -/
theorem integral_pi_gaussianReal_coord (k : κ) :
    ∫ ω : κ → ℝ, ω k ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = 0 := by
  rw [integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
    (by fun_prop)]
  simp

end ProbabilityTheory
