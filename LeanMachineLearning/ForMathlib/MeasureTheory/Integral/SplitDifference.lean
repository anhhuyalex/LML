/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Differences of integrals through a product splitting

* `MeasureTheory.integral_integral_eq_sub_of_measurePreserving_prod`: if a measure-preserving
  map splits the data into old and new parts and a function of the split data is a difference,
  its iterated integral is the difference of the two integrals.
* `MeasureTheory.log_integral_exp_add_sub_log_integral_exp`: adding a term to an exponent
  changes the log normalizer by the log of a tilted average.
-/

@[expose] public section

namespace MeasureTheory

/-- The iterated integral of `f` is a difference of integrals when `f ∘ e` is one, for a
measure-preserving `e`. Only a.e. strong measurability of `f` is needed. -/
theorem integral_integral_eq_sub_of_measurePreserving_prod {A B Ω E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure A} [SFinite P] {ν : Measure B} [IsProbabilityMeasure ν]
    {Q : Measure Ω} {e : Ω → A × B} (he : MeasurePreserving e Q (P.prod ν)) {f : A × B → E}
    (hf : AEStronglyMeasurable f (P.prod ν)) {L : Ω → E} {L₀ : A → E} (hL : Integrable L Q)
    (hL₀ : Integrable L₀ P) (h : ∀ d, f (e d) = L d - L₀ (e d).1) :
    ∫ a, ∫ b, f (a, b) ∂ν ∂P = (∫ d, L d ∂Q) - ∫ a, L₀ a ∂P := by
  have hmp : MeasurePreserving (Prod.fst ∘ e) Q P := measurePreserving_fst.comp he
  have hold := hmp.integrable_comp_of_integrable hL₀
  have hfi : Integrable f (P.prod ν) :=
    (he.integrable_comp hf).1 ((hL.sub hold).congr (ae_of_all _ fun d => (h d).symm))
  have hmap : ∫ p, f p ∂(P.prod ν) = ∫ d, f (e d) ∂Q := by
    rw [← he.map_eq, integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hf)]
  have hold' : ∫ d, L₀ (e d).1 ∂Q = ∫ a, L₀ a ∂P := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hL₀.aestronglyMeasurable)]
    rfl
  rw [← integral_prod f hfi, hmap, integral_congr_ae (ae_of_all _ h), ← hold']
  exact integral_sub hL hold

/-- The log normalizer changes by the log of a tilted average, over any measure. -/
theorem log_integral_exp_add_sub_log_integral_exp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [NeZero μ] {e a : α → ℝ} (he : Integrable (fun x => Real.exp (e x)) μ)
    (hea : Integrable (fun x => Real.exp (e x + a x)) μ) :
    Real.log (∫ x, Real.exp (e x + a x) ∂μ) - Real.log (∫ x, Real.exp (e x) ∂μ) =
      Real.log (∫ x, Real.exp (a x) ∂(μ.tilted e)) := by
  rw [integral_exp_tilted, Real.log_div]
  · rfl
  · exact (integral_exp_pos (f := e + a) hea).ne'
  · exact (integral_exp_pos he).ne'

end MeasureTheory
