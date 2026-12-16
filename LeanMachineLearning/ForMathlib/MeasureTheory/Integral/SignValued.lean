/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exponential integrals of sign valued random variables

A random variable with values in `{-1, 1}` has its Laplace transform determined by its mean:
`∫ exp (a X) = cosh a + (∫ X) sinh a`.
-/

@[expose] public section

namespace MeasureTheory

/-- **Laplace transform of a random sign.** If `X = ±1` a.e. under a probability measure then
`∫ exp (a X) = cosh a + (∫ X) sinh a`, because `exp (a X) = cosh a + X sinh a`. -/
theorem integral_exp_mul_of_eq_one_or_neg_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (h : ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1) (a : ℝ) :
    ∫ ω, Real.exp (a * X ω) ∂μ = Real.cosh a + (∫ ω, X ω ∂μ) * Real.sinh a := by
  have hi : Integrable X μ := (integrable_const (1 : ℝ)).mono' hX <| h.mono fun ω hω => by
    rcases hω with hω | hω <;> simp [hω]
  have he : (fun ω => Real.exp (a * X ω)) =ᵐ[μ] fun ω => Real.cosh a + X ω * Real.sinh a :=
    h.mono fun ω hω => by
      rcases hω with hω | hω
      · simp only [hω, mul_one, one_mul, Real.cosh_add_sinh]
      · simp only [hω, mul_neg_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  rw [integral_congr_ae he, integral_add (integrable_const _) (hi.mul_const _), integral_const,
    integral_mul_const, probReal_univ, one_smul]

end MeasureTheory
