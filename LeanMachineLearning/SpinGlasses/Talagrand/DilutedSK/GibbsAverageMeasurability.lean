/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Measurability of Gibbs averages in the disorder

Expectations over the disorder of Gibbs averages (Talagrand's Section 6.4) are Bochner integrals,
so the Gibbs averages must be measurable functions of the disorder `ω = (r, t)`, otherwise the
integral is the junk value `0`.

* `SpinGlasses.measurable_integral_mul_exp_dilutedEnergy_single`: the unnormalized Gibbs integral
  `∫ F e^{E_ω} dμ` is measurable in `ω`.
* `SpinGlasses.measurable_integral_tilted_dilutedEnergy`: so is the Gibbs average of a measurable
  observable.
(For the product of the marginals of the Gibbs measure, finite spins, see
`MeasureTheory.measurable_integral_pi_marginals` in `ForMathlib`.)
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X] [MeasurableSpace T]

/-- The unnormalized Gibbs integral `∫ F e^{E_ω} dμ` is a measurable function of the disorder. -/
theorem measurable_integral_mul_exp_dilutedEnergy_single (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) {F : (ι → X) → ℝ} (hF : Measurable F)
    (μ : Measure (ι → X)) [SFinite μ] :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, F σ * Real.exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ) ∂μ := by
  set Ω := {I : Finset ι // I.card = p} → ℕ × (ℕ → T)
  have hz : Measurable fun z : Ω × (ι → X) =>
      ((fun I => (z.1 I).1, (fun I => (z.1 I).2, z.2)) :
        ({I : Finset ι // I.card = p} → ℕ) ×
          (({I : Finset ι // I.card = p} → ℕ → T) × (ι → X))) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_snd)
    · exact measurable_pi_iff.2 fun I => measurable_fst.comp ((measurable_pi_apply I).comp
        measurable_fst)
    · exact measurable_pi_iff.2 fun I => measurable_snd.comp ((measurable_pi_apply I).comp
        measurable_fst)
  have hE : Measurable fun z : Ω × (ι → X) => F z.2 * Real.exp (dilutedEnergy p θ
      (fun I => (z.1 I).1) (fun I => (z.1 I).2) z.2) :=
    (hF.comp measurable_snd).mul (Real.measurable_exp.comp
      ((measurable_dilutedEnergy_uncurry p hθ).comp hz))
  exact (hE.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- The Gibbs average of a measurable observable is a measurable function of the disorder. -/
theorem measurable_integral_tilted_dilutedEnergy (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) {f : (ι → X) → ℝ} (hf : Measurable f)
    (μ : Measure (ι → X)) [SFinite μ] :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, f σ ∂μ.tilted (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) := by
  simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  refine Measurable.div ?_ ?_
  · simpa only [mul_comm] using measurable_integral_mul_exp_dilutedEnergy_single p hθ hf μ
  · simpa only [one_mul] using measurable_integral_mul_exp_dilutedEnergy_single p hθ
      (measurable_const (a := (1 : ℝ))) μ

end SpinGlasses
