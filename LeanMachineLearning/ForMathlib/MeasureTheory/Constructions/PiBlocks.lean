/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The coordinates of a linear model grouped by observation

A linear model with a random matrix has one family of random variables for the entries of the
matrix, one for the noise and one for the observations. This file regroups them, so that every
observation forms one block with its row of the matrix and its noise. Under product measures the
blocks are independent.

## Main results

* `MeasureTheory.measurePreserving_sumElim_blocks`: the regrouping preserves the product measures.
-/

public section

namespace MeasureTheory

variable {ι κ A W Y X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace A] [MeasurableSpace W]
  [MeasurableSpace Y] [MeasurableSpace X] {ρ : Measure A} {ω : Measure W} {ν : Measure Y}
  {μ : Measure X} [SigmaFinite ρ] [SigmaFinite ω] [SigmaFinite ν] [SFinite μ]

/-- **Grouping the coordinates of a linear model by observation.** The block `b.1 k` contains the
row `k` of the matrix, the entry `k` of the field, the hidden noise `k` and the observation `k`. The
pair `b.2` contains the noise of the side channel and the signal. The map from the blocks to the
usual coordinates preserves the product measures. -/
theorem measurePreserving_sumElim_blocks :
    MeasurePreserving (fun b : (κ → ((ι → A) × A) × (W × Y)) × ((ι → A) × X) =>
      (((Sum.elim (fun p : κ × ι => (b.1 p.1).1.1 p.2) (Sum.elim (fun k => (b.1 k).1.2) b.2.1) :
        (κ × ι) ⊕ κ ⊕ ι → A), (b.2.2, fun k => (b.1 k).2.1)), fun k => (b.1 k).2.2))
      ((Measure.pi fun _ => ((Measure.pi fun _ => ρ).prod ρ).prod (ω.prod ν)).prod
        ((Measure.pi fun _ => ρ).prod μ))
      (((Measure.pi fun _ => ρ).prod (μ.prod (Measure.pi fun _ => ω))).prod
        (Measure.pi fun _ => ν)) := by
  have e1 := measurePreserving_arrowProdEquivProdArrow ((ι → A) × A) (W × Y) κ
    (fun _ => (Measure.pi fun _ => ρ).prod ρ) (fun _ => ω.prod ν)
  have e2 := measurePreserving_arrowProdEquivProdArrow (ι → A) A κ
    (fun _ => Measure.pi fun _ => ρ) (fun _ => ρ)
  have e3 := measurePreserving_arrowProdEquivProdArrow W Y κ (fun _ => ω) (fun _ => ν)
  have c := (TauCeti.measurePreserving_curry (fun (_ : κ) (_ : ι) => ρ)).symm
  have s1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ ι => ρ)
  have s2 := measurePreserving_sumPiEquivProdPi_symm (fun _ : (κ × ι) ⊕ κ ⊕ ι => ρ)
  -- the coordinates of the Gaussian parameters
  have b1 := (s2.comp (c.prod s1)).comp (measurePreserving_prodAssoc
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => ρ) (Measure.pi fun _ : κ => ρ)
    (Measure.pi fun _ : ι => ρ))
  -- the noise, the observations and the signal
  have b2 := (measurePreserving_prodAssoc μ (Measure.pi fun _ : κ => ω)
    (Measure.pi fun _ : κ => ν)).symm.comp (Measure.measurePreserving_swap (ν := μ)
      (μ := (Measure.pi fun _ : κ => ω).prod (Measure.pi fun _ : κ => ν)))
  have b3 := (measurePreserving_prodAssoc (Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => ρ)
    (μ.prod (Measure.pi fun _ : κ => ω)) (Measure.pi fun _ : κ => ν)).symm.comp (b1.prod b2)
  have b4 := (b3.comp (measurePreserving_prodProdProdComm _ _ _ _)).comp
    (((e2.prod e3).comp e1).prod (.id ((Measure.pi fun _ : ι => ρ).prod μ)))
  convert b4 using 1
  funext b
  refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) rfl
  rcases j with p | k | i <;> rfl

end MeasureTheory
