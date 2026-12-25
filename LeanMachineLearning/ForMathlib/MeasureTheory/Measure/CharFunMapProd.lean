/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Characteristic function of a function of two independent variables

`MeasureTheory.charFun_map_prod`: the characteristic function of the law of `F (a, b)` under a
product measure is the integral over `a` of the characteristic functions of the laws of `F (a, ·)`.
For independent random variables this is the law of total expectation.
-/

public section

namespace MeasureTheory

/-- **Total expectation for characteristic functions.** For finite measures `μ` and `ν` and a
measurable `F`, the characteristic function of the image of `μ.prod ν` under `F` is the integral
over `a` of the characteristic function of the image of `ν` under `b ↦ F (a, b)`. -/
theorem charFun_map_prod {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {F : α × β → E} (hF : Measurable F) (t : E) :
    charFun ((μ.prod ν).map F) t = ∫ a, charFun (ν.map fun b => F (a, b)) t ∂μ := by
  have hint : Integrable (fun p => Complex.exp (inner ℝ (F p) t * Complex.I)) (μ.prod ν) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply, integral_map hF.aemeasurable (by fun_prop), integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact ((charFun_apply t).trans
    (integral_map (hF.comp measurable_prodMk_left).aemeasurable (by fun_prop))).symm

end MeasureTheory

end
