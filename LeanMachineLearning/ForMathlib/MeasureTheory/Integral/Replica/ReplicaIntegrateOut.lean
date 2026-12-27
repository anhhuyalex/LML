/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate

/-!
# Integrating out one coordinate of a product measure

A function that depends on the coordinate `d` only through one evaluation `ρ d` can be integrated in
`ρ d` first: the coordinate is replaced by an independent copy and averaged. For an i.i.d. sample
this integrates out one replica.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace MeasureTheory

/-- Resampling integrates out a coordinate when the remaining vector-valued observable is
unchanged by updates there. The coordinate spaces and measures may depend on the index;
integrability is the only analytic input. -/
theorem integral_pi_integrate_out_coordinate {R E : Type*} [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : R → Type*} [∀ r, MeasurableSpace (X r)]
    (μ : (r : R) → Measure (X r)) [∀ r, IsProbabilityMeasure (μ r)] (d : R)
    (Φ : (∀ r, X r) → X d → E) (hΦ : ∀ ρ s t, Φ (Function.update ρ d s) t = Φ ρ t)
    (hf : Integrable (fun ρ => Φ ρ (ρ d)) (Measure.pi μ)) :
    ∫ ρ, Φ ρ (ρ d) ∂(Measure.pi μ) = ∫ ρ, (∫ t, Φ ρ t ∂μ d) ∂(Measure.pi μ) := by
  rw [integral_pi_eq_integral_update μ d hf]
  simp only [Function.update_self, hΦ]

/-- The version of `integral_pi_integrate_out_coordinate` for functions with values in `[0, ∞]`. The
other factors of the product can be σ-finite. -/
theorem lintegral_pi_integrate_out_coordinate {R : Type*} [Fintype R] [DecidableEq R]
    {X : R → Type*} [∀ r, MeasurableSpace (X r)] (μ : (r : R) → Measure (X r))
    [∀ r, SigmaFinite (μ r)] (d : R) [IsProbabilityMeasure (μ d)] {Φ : (∀ r, X r) → X d → ℝ≥0∞}
    (hm : Measurable (Function.uncurry Φ)) (hΦ : ∀ ρ s t, Φ (Function.update ρ d s) t = Φ ρ t) :
    ∫⁻ ρ, Φ ρ (ρ d) ∂(Measure.pi μ) = ∫⁻ ρ, (∫⁻ t, Φ ρ t ∂μ d) ∂(Measure.pi μ) := by
  have h : Measurable fun ρ : ∀ r, X r => Φ ρ (ρ d) :=
    hm.comp (show Measurable fun ρ : ∀ r, X r => (ρ, ρ d) by fun_prop)
  rw [← (TauCeti.measurePreserving_update_prod_pi μ d).lintegral_comp h]
  simp only [Function.update_self, hΦ]
  exact lintegral_prod (f := Function.uncurry Φ) hm.aemeasurable

end MeasureTheory
