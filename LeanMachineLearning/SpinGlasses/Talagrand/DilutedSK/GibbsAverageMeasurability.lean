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
* `SpinGlasses.measurable_integral_pi_marginals`: for finite spin spaces, the average of a function
  of the configuration against the product of the marginals of the Gibbs measure is measurable
  in `ω` (the "product measure with the means of the Gibbs measure" of (6.42)).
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

omit [LinearOrder ι] in
/-- **Averages against the product of the marginals, finite spins.** Let `G ω` be probability
measures on `ι → X` (`ι`, `X` finite), measurable in `ω` in the sense that `ω ↦ G ω s` is measurable
for every set `s`, and `Φ ω ρ` measurable in `ω` for each configuration `ρ`. Then
`ω ↦ ∫ Φ ω ρ d(⊗_k (G ω).map (eval k))` is measurable: it is the finite sum
`∑_ρ Φ ω ρ ∏_k G ω {σ | σ k = ρ k}`. -/
theorem measurable_integral_pi_marginals {Ω : Type*} [MeasurableSpace Ω] [Finite X]
    [MeasurableSingletonClass X] (G : Ω → Measure (ι → X)) [∀ ω, IsProbabilityMeasure (G ω)]
    (hG : ∀ s : Set (ι → X), MeasurableSet s → Measurable fun ω => G ω s)
    (Φ : Ω → (ι → X) → ℝ) (hΦ : ∀ ρ, Measurable fun ω => Φ ω ρ) :
    Measurable fun ω => ∫ ρ, Φ ω ρ ∂Measure.pi fun k : ι => (G ω).map (fun σ : ι → X => σ k) := by
  classical
  have := Fintype.ofFinite X
  have hsing : ∀ ω (ρ : ι → X), (Measure.pi fun k : ι => (G ω).map (fun σ : ι → X => σ k)) {ρ} =
      ∏ k, G ω {σ | σ k = ρ k} := fun ω ρ => by
    rw [Measure.pi_singleton]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _)]
    rfl
  have hfin : ∀ ω, ∫ ρ, Φ ω ρ ∂Measure.pi (fun k : ι => (G ω).map (fun σ : ι → X => σ k)) =
      ∑ ρ : ι → X, (∏ k, (G ω {σ | σ k = ρ k}).toReal) * Φ ω ρ := fun ω => by
    rw [integral_fintype]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [smul_eq_mul, Measure.real, hsing, ENNReal.toReal_prod]
    · exact Integrable.of_finite
  simp only [hfin]
  refine Finset.measurable_sum _ fun ρ _ => (Finset.measurable_prod _ fun k _ => ?_).mul (hΦ ρ)
  exact ENNReal.measurable_toReal.comp
    (hG _ (measurableSet_eq_fun (measurable_pi_apply k) measurable_const))

end SpinGlasses
