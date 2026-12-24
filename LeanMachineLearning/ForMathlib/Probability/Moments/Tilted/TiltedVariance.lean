/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

/-!
# The variance under a tilted measure

The variance of `X` under `μ.tilted f`, the probability measure with density proportional to
`exp f` with respect to `μ`, in terms of the unnormalized integrals `∫ X² exp f`, `∫ X exp f` and
`∫ exp f`.

## Main statements

* `ProbabilityTheory.variance_tilted_eq`: the formula, for every measure `μ`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The variance under a tilted measure.** If `X² exp f` is integrable, the variance of `X` under
the probability measure with density proportional to `exp f` is
`(∫ X² exp f) / (∫ exp f) - ((∫ X exp f) / (∫ exp f))²`. -/
theorem variance_tilted_eq {X f : α → ℝ} (hX : AEStronglyMeasurable X μ)
    (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hX2 : Integrable (fun x => X x ^ 2 * Real.exp (f x)) μ) :
    Var[X; μ.tilted f] = (∫ x, X x ^ 2 * Real.exp (f x) ∂μ) / (∫ x, Real.exp (f x) ∂μ) -
      ((∫ x, X x * Real.exp (f x) ∂μ) / ∫ x, Real.exp (f x) ∂μ) ^ 2 := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hf
  have hL2 : MemLp X 2 (μ.tilted f) := by
    rw [memLp_two_iff_integrable_sq (hX.mono_ac (tilted_absolutelyContinuous μ f)),
      integrable_tilted_iff hf]
    simpa only [smul_eq_mul, mul_comm] using hX2
  have hI (g : α → ℝ) : ∫ x, g x ∂(μ.tilted f) =
      (∫ x, g x * Real.exp (f x) ∂μ) / ∫ x, Real.exp (f x) ∂μ := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (.of_forall fun x => by simp only [smul_eq_mul]; ring)
  rw [variance_eq_sub hL2, hI X]
  exact congrArg (· - _) (hI fun x => X x ^ 2)

end ProbabilityTheory
