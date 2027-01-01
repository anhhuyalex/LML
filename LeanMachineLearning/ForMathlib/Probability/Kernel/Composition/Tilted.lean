/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint laws with an exponential density, as a marginal and a tilted conditional law

Let `(ω, x)` have the density `exp (E ω x)` with respect to a product measure `ρ ⊗ μ`. Then `ω` has
the density `∫ exp (E ω x) dμ(x)` with respect to `ρ`, and the conditional law of `x` given `ω` is
`μ` tilted by `E ω`. In the language of inference, `ω` are the observations, `μ` is the prior and
the tilted measure is the posterior.

## Main results

* `MeasureTheory.Measure.withDensity_compProd_tilted`.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace MeasureTheory.Measure

/-- **A joint law with an exponential density is the marginal law followed by the tilted law.** If
the kernel `κ` is given by `κ ω = μ.tilted (E ω)`, then the measure with the density
`∫ exp (E ω x) dμ(x)` with respect to `ρ`, followed by `κ`, is the measure with the density
`exp (E ω x)` with respect to `ρ ⊗ μ`. -/
theorem withDensity_compProd_tilted {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ρ : Measure Ω} [SFinite ρ] {μ : Measure X} [SFinite μ] [NeZero μ] {E : Ω → X → ℝ}
    (hE : Measurable (Function.uncurry E)) (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)
    {κ : Kernel Ω X} [IsSFiniteKernel κ] (hκ : ∀ ω, κ ω = μ.tilted (E ω)) :
    (ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) ⊗ₘ κ =
      (ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2)) := by
  have hEe : Measurable fun p : Ω × X => exp (E p.1 p.2) := hE.exp
  have hZ : Measurable fun ω => ∫ x, exp (E ω x) ∂μ :=
    hEe.stronglyMeasurable.integral_prod_right'.measurable
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_compProd hg, lintegral_withDensity_eq_lintegral_mul _ hZ.ennreal_ofReal
    hg.lintegral_kernel_prod_right', lintegral_withDensity_eq_lintegral_mul _ hEe.ennreal_ofReal hg,
    lintegral_prod _ (hEe.ennreal_ofReal.mul hg).aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hgω : Measurable fun x => g (ω, x) := hg.comp measurable_prodMk_left
  have heω : Measurable fun x => exp (E ω x) := hEe.comp measurable_prodMk_left
  have hpos : 0 < ∫ x, exp (E ω x) ∂μ := integral_exp_pos (hi ω)
  simp only [Pi.mul_apply]
  rw [hκ, tilted_eq_withDensity_ofReal, lintegral_withDensity_eq_lintegral_mul _
    (heω.div_const _).ennreal_ofReal hgω, ← lintegral_const_mul _
      ((heω.div_const _).ennreal_ofReal.mul hgω)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']

end MeasureTheory.Measure
