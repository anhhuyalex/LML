/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# A tilt of one factor of a product measure

`MeasureTheory.Measure.prod_tilted_right_tilted`: a tilt of the second factor of a product measure
can be moved into the tilt of the product. The first factor may be infinite, for example Lebesgue
measure. For two tilted factors see `MeasureTheory.Measure.tilted_prod_tilted`.
-/

public section

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β}

/-- A tilt of the second factor of a product can be moved into the tilt of the product. -/
theorem Measure.prod_tilted_right_tilted (μ : Measure α) [SFinite ν] [NeZero ν] {f : β → ℝ}
    (hf : Measurable f) (hfi : Integrable (fun y => Real.exp (f y)) ν) {g : α × β → ℝ}
    (hg : Measurable g) :
    (μ.prod (ν.tilted f)).tilted g = (μ.prod ν).tilted fun p => f p.2 + g p := by
  set Z := ∫ y, Real.exp (f y) ∂ν
  have hZ : 0 < Z := integral_exp_pos hfi
  have h1 : ν.tilted f = ν.withDensity fun y => ENNReal.ofReal (Real.exp (f y - Real.log Z)) := by
    rw [Measure.tilted]
    simp only [Real.exp_sub, Real.exp_log hZ, Z]
  have h2 : Measurable fun y => f y - Real.log Z := hf.sub_const _
  have h3 : Measurable fun y => ENNReal.ofReal (Real.exp (f y - Real.log Z)) :=
    (Real.measurable_exp.comp h2).ennreal_ofReal
  rw [h1, prod_withDensity_right h3,
    Measure.tilted_withDensity_exp _ (h := fun p : α × β => f p.2 - Real.log Z)
      (h2.comp measurable_snd) hg,
    ← Measure.tilted_add_const (μ.prod ν) (fun p => f p.2 + g p) (-Real.log Z)]
  congr 1
  funext p
  ring

end MeasureTheory
