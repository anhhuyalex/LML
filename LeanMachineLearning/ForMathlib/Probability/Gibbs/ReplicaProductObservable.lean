/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaGibbsRatio
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A product observable of independent replicas, in site-major layout

The `κ` replicas of a Gibbs measure on `ι → X` are the Gibbs measure on `ι → κ → X` of the summed
energy; an observable that is a product of one observable per replica has the product of the
single-replica expectations (`integral_prod_comp_transpose_tilted`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]

/-- **Independent replicas of a Gibbs measure, site-major layout.** The `κ` replicas of the Gibbs
measure `(⊗_ι η).tilted E` live on `ι → κ → X` (site `j`, replica `l`) with the energy
`∑_l E (σ · l)` and the base measure `⊗_ι ⊗_κ η`. A product `∏_l F l (σ · l)` of observables of
the single replicas has expectation `∏_l ∫ F l d((⊗_ι η).tilted E)`. -/
theorem integral_prod_comp_transpose_tilted (η : Measure X) [SigmaFinite η]
    {E : (ι → X) → ℝ} (F : κ → (ι → X) → ℝ) :
    ∫ σ : ι → κ → X, ∏ l, F l (fun j => σ j l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η).tilted
          (fun σ => ∑ l, E (fun j => σ j l)) =
      ∏ l, ∫ τ, F l τ ∂(Measure.pi fun _ : ι => η).tilted E := by
  let e : (ι → κ → X) ≃ᵐ (κ → ι → X) :=
    { Equiv.piComm fun (_ : ι) (_ : κ) => X with
      measurable_toFun := Measurable.of_eval fun l => Measurable.of_eval fun j =>
        (measurable_pi_apply l).comp (measurable_pi_apply j)
      measurable_invFun := Measurable.of_eval fun j => Measurable.of_eval fun l =>
        (measurable_pi_apply j).comp (measurable_pi_apply l) }
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => η) :=
    measurePreserving_pi_pi_swap fun (_ : ι) (_ : κ) => η
  have hmap := map_tilted_measurableEquiv e hmp
    (e := fun σ : ι → κ → X => ∑ l, E (fun j => σ j l))
  have h1 : ∫ σ : ι → κ → X, ∏ l, F l (fun j => σ j l)
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η).tilted
        (fun σ => ∑ l, E (fun j => σ j l)) =
      ∫ τ : κ → ι → X, ∏ l, F l (τ l)
        ∂((Measure.pi fun _ : ι => Measure.pi fun _ : κ => η).tilted
          (fun σ => ∑ l, E (fun j => σ j l))).map e := by
    rw [integral_map_equiv e]
    rfl
  rw [h1, hmap]
  have h2 := pi_tilted_eq_tilted_pi (ι := κ) (μ := Measure.pi fun _ : ι => η) (E := E)
  have h3 : ((Measure.pi fun _ : κ => Measure.pi fun _ : ι => η).tilted
      (fun σ : κ → ι → X => ∑ l, E (σ l))) =
      Measure.pi fun _ : κ => (Measure.pi fun _ : ι => η).tilted E := h2.symm
  have h4 : (fun σ : ι → κ → X => ∑ l, E (fun j => σ j l)) ∘ e.symm =
      fun τ : κ → ι → X => ∑ l, E (τ l) := rfl
  rw [h4, h3]
  exact integral_fintype_prod_eq_prod (fun l => F l)

end MeasureTheory
