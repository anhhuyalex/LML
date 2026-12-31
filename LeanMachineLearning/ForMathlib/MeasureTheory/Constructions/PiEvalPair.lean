/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import TauCeti.MeasureTheory.Constructions.Pi

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Two coordinates of a product of equal probability measures

## Main result

* `MeasureTheory.integrable_and_integral_pi_pair`
-/

public section

open MeasureTheory

namespace MeasureTheory

/-- The integral over a product `G ^ J` of a function of the coordinates `a` and `b`, which may
coincide. -/
theorem integrable_and_integral_pi_pair {A J F : Type*} [MeasurableSpace A] [Fintype J]
    [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Measure A}
    [IsProbabilityMeasure G] {φ : A → F} {χ : A × A → F}
    (hφ : Integrable φ G) (hχ : Integrable χ (G.prod G)) (a b : J) :
    Integrable (fun σ : J → A => if a = b then φ (σ a) else χ (σ a, σ b))
        (Measure.pi fun _ : J => G) ∧
      ∫ σ : J → A, (if a = b then φ (σ a) else χ (σ a, σ b)) ∂(Measure.pi fun _ : J => G) =
        if a = b then ∫ x, φ x ∂G else ∫ p, χ p ∂(G.prod G) := by
  by_cases h : a = b
  · have hm := measurePreserving_eval (fun _ : J => G) a
    simp only [h, ite_true] at hm ⊢
    exact ⟨hm.integrable_comp_of_integrable hφ,
      hm.integral_comp_of_aestronglyMeasurable hφ.aestronglyMeasurable⟩
  · have hm := TauCeti.measurePreserving_eval_pair (fun _ : J => G) h
    simp only [h, ite_false]
    exact ⟨hm.integrable_comp_of_integrable hχ,
      hm.integral_comp_of_aestronglyMeasurable hχ.aestronglyMeasurable⟩

end MeasureTheory
