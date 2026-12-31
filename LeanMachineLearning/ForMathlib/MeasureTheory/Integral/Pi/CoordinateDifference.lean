/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinatePair
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Vanishing of a centred coordinate difference against an invariant observable

Under a product of probability measures, `(f_x (σ x) - f_y (σ y)) • G σ` integrates to zero when
`G` does not depend on the coordinates `x ≠ y` and `f_x`, `f_y` have equal means. This is the
vanishing mechanism of Talagrand's Lemma 1.11.4 (spin differences at the decoupled endpoint), stated
for arbitrary coordinate spaces, measures and a vector-valued `G`.
-/

@[expose] public section

namespace MeasureTheory

/-- **Vanishing of a coordinate difference under a product measure.** If `G : (∀ i, X i) → E` does
not depend on the coordinates `x ≠ y`, and the integrable `f_x`, `f_y` have equal means under
`μ x`, `μ y`, then `∫ (f_x (σ x) - f_y (σ y)) • G σ ∂(Measure.pi μ) = 0`. -/
theorem integral_pi_sub_smul_eq_zero_of_invariant {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ι → Type*} [(i : ι) → MeasurableSpace (X i)]
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (x y : ι) (hxy : x ≠ y) (f_x : X x → ℝ) (f_y : X y → ℝ)
    (hfx : Integrable f_x (μ x)) (hfy : Integrable f_y (μ y))
    (h_mean : (∫ t, f_x t ∂μ x) = (∫ t, f_y t ∂μ y)) (G : (∀ i, X i) → E)
    (hx : ∀ σ t, G (Function.update σ x t) = G σ)
    (hy : ∀ σ t, G (Function.update σ y t) = G σ)
    (hint : Integrable (fun σ => (f_x (σ x) - f_y (σ y)) • G σ) (Measure.pi μ)) :
    ∫ σ, (f_x (σ x) - f_y (σ y)) • G σ ∂Measure.pi μ = 0 := by
  rw [integral_pi_smul_pair_of_invariant μ x y hxy (fun a b => f_x a - f_y b) G hx hy hint]
  have hm : (∫ a, ∫ b, f_x a - f_y b ∂μ y ∂μ x) = (∫ a, f_x a ∂μ x) - ∫ b, f_y b ∂μ y := by
    simp_rw [integral_sub (integrable_const _) hfy, integral_const, probReal_univ, one_smul]
    rw [integral_sub hfx (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hm, h_mean, sub_self, zero_smul]

end MeasureTheory
