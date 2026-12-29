/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Gibbs average on a finite product of uniform spaces as a weighted sum

The Gibbs measure with energy `E` on `ι → Ω` with the uniform a priori law is the tilt of
`⊗_i uniformOn univ`; the average of an observable `f` is `∑_σ (e^{E σ} / ∑_τ e^{E τ}) f σ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

namespace MeasureTheory

/-- **The Gibbs average on a finite product with the uniform a priori law** is the average with the
Boltzmann weights `e^{E σ} / ∑_τ e^{E τ}`. -/
theorem integral_tilted_pi_uniformOn_eq_sum {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    (E f : (ι → Ω) → ℝ) :
    ∫ σ, f σ ∂(Measure.pi fun _ : ι => uniformOn (univ : Set Ω)).tilted E =
      ∑ σ, (Real.exp (E σ) / ∑ τ, Real.exp (E τ)) * f σ := by
  have hc : (Fintype.card (ι → Ω) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [integral_tilted_eq_div]
  simp only [integral_pi_uniformOn_univ, smul_eq_mul]
  rw [mul_div_mul_left _ _ (inv_ne_zero hc), sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring
end MeasureTheory
