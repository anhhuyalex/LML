/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState

/-!
# The Gibbs average as a ratio over the smaller system, and its measurability

Removing a set `A` of sites, the Gibbs average of an observable `f` of the diluted model is
`⟨f⟩ = ⟨Av f ℰ⟩_- / ⟨Av ℰ⟩_-` (Talagrand (6.72)): `⟨·⟩_-` is the Gibbs average of the system on the
sites outside `A` (with the same counts and parameters, restricted), `Av` is the average over the
spins of `A`, and `ℰ = exp(E_cav)` is the exponential of the energy of the clauses meeting `A`.
Written for a general spin space `(X, η)` and bounded measurable `f` and `θ`. These are the
iterated-integral forms of the statements about the cavity law of `CavityLaw.lean`, to which they
reduce (`integral_cavityLaw`); the hypothesis `|θ| ≤ Sθ` is used only as the upper bound
`θ ≤ Sθ`.

Expectations over the disorder of Gibbs averages (Talagrand's Section 6.4) are Bochner integrals,
so the Gibbs averages must be measurable functions of the disorder `ω = (r, t)`, otherwise the
integral is the junk value `0`. This is the second part of the file. (For the product of the
marginals of the Gibbs measure, finite spins, see `MeasureTheory.measurable_integral_pi_marginals`
in `ForMathlib`.)

## Main declarations

* `SpinGlasses.integral_tilted_dilutedEnergy_eq_cavity_div`: the identity (6.72).
* `SpinGlasses.measurable_integral_mul_exp_dilutedEnergy_single`: the unnormalized Gibbs integral
  `∫ F e^{E_ω} dμ` is measurable in `ω`.
* `SpinGlasses.measurable_integral_tilted_dilutedEnergy`: so is the Gibbs average of a measurable
  observable.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.20), (6.72), (6.77).
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

section CavityRatio

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X]

/-- The unnormalized Gibbs integral of a bounded measurable `g` is the integral over the sites
outside `A` of the cavity integral of `g ℰ`, weighted by `exp` of the energy of the smaller
system. -/
theorem integral_mul_exp_dilutedEnergy_eq_integral_cavity (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (η : Measure X) [IsProbabilityMeasure η] (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (A : Finset ι) {g : (ι → X) → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ σ, |g σ| ≤ C) :
    ∫ σ, g σ * exp (dilutedEnergy p θ r t σ) ∂(Measure.pi fun _ : ι => η) =
      ∫ ρ, (∫ τ, g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)) *
          exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)) *
        exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η) := by
  have hθB : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  have := isProbabilityMeasure_cavityLaw_of_le hθm hθB η A (r ∘ restrictClause A)
    (t ∘ restrictClause A)
  rw [integral_mul_exp_dilutedEnergy_eq_mul_integral_cavityLaw_of_le hθm hθB η A r t hg hC,
    integral_cavityLaw η A _ _ (integrable_mul_exp_dilutedEnergy_of_le hθm hθB _ t hg hC),
    integral_tilted_eq_div]
  have hZ : 0 < ∫ ρ, exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ)
      ∂(Measure.pi fun _ : {j // j ∉ A} => η) :=
    integral_exp_pos_of_ae_le (measurable_dilutedEnergy p hθm _ _).aemeasurable
      (ae_of_all _ (dilutedEnergy_le_sum hθB _ _))
  rw [mul_div_cancel₀ _ hZ.ne']

/-- **The Gibbs average as a ratio over the smaller system (6.72).** For bounded measurable
`f`, the Gibbs average `⟨f⟩` of the diluted model equals `⟨Av f ℰ⟩_- / ⟨Av ℰ⟩_-`, where
`⟨·⟩_-` is the Gibbs average of the system on the sites outside `A`, `Av` is the integral over the
spins of `A` (written `∂η` coordinatewise), and `ℰ` is the exponential of the energy of the
clauses meeting `A`. -/
theorem integral_tilted_dilutedEnergy_eq_cavity_div (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (η : Measure X) [IsProbabilityMeasure η] (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (A : Finset ι) {f : (ι → X) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    ∫ σ, f σ ∂(Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t) =
      (∫ ρ, ∫ τ, f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)) *
          exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) /
      (∫ ρ, ∫ τ, exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) := by
  have hθB : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  have := isProbabilityMeasure_cavityLaw_of_le hθm hθB η A (r ∘ restrictClause A)
    (t ∘ restrictClause A)
  have h1 := integrable_mul_exp_dilutedEnergy_of_le hθm hθB
    (fun I => if Disjoint I.val A then 0 else r I) t (μ := cavityLaw p θ η A
      (r ∘ restrictClause A) (t ∘ restrictClause A)) hf hC
  have h2 := integrable_mul_exp_dilutedEnergy_of_le hθm hθB
    (fun I => if Disjoint I.val A then 0 else r I) t (μ := cavityLaw p θ η A
      (r ∘ restrictClause A) (t ∘ restrictClause A)) (g := fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp)
  simp only [one_mul] at h2
  rw [integral_tilted_dilutedEnergy_eq_integral_cavityLaw_div_of_le hθm hθB η A r t hf hC,
    integral_cavityLaw η A _ _ h1, integral_cavityLaw η A _ _ h2]

end CavityRatio

section Measurability

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X] [MeasurableSpace T]

/-- The unnormalized Gibbs integral `∫ F e^{E_ω} dμ` is a measurable function of the disorder. -/
theorem measurable_integral_mul_exp_dilutedEnergy_single (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) {F : (ι → X) → ℝ} (hF : Measurable F)
    (μ : Measure (ι → X)) [SFinite μ] :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, F σ * Real.exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ) ∂μ := by
  have hE : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × (ι → X) =>
      F z.2 * Real.exp (dilutedEnergy p θ (fun I => (z.1 I).1) (fun I => (z.1 I).2) z.2) :=
    (hF.comp measurable_snd).mul
      (Real.measurable_exp.comp (measurable_dilutedEnergy_prod_disorder hθ))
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

end Measurability

end SpinGlasses
