/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# The Gibbs average as a ratio over the smaller system (Talagrand (6.72), (6.77))

Removing a set `A` of sites, the Gibbs average of an observable `f` of the diluted model is
`⟨f⟩ = ⟨Av f ℰ⟩_- / ⟨Av ℰ⟩_-` (6.72): `⟨·⟩_-` is the Gibbs average of the system on the sites
outside `A` (with the same counts and parameters, restricted), `Av` is the average over the spins
of `A`, and `ℰ = exp(E_cav)` is the exponential of the energy of the clauses meeting `A`.  Written
for a general spin space `(X, η)` and bounded measurable `f` and `θ`.

## Main declarations

* `SpinGlasses.integral_tilted_dilutedEnergy_eq_cavity_div`: the identity (6.72).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.20), (6.72), (6.77).
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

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
          exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)) *
        exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η) := by
  have hEm := measurable_dilutedEnergy p hθm r t
  have hEbd : ∀ σ : ι → X, dilutedEnergy p θ r t σ ≤ ∑ I, ∑ k ∈ range (r I), Sθ (t I k) :=
    fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ r t hθ univ σ)
  have hint : Integrable (fun σ => g σ * exp (dilutedEnergy p θ r t σ))
      (Measure.pi fun _ : ι => η) := by
    refine Integrable.of_bound ((hg.mul (measurable_exp.comp hEm)).aestronglyMeasurable)
      (C * exp (∑ I, ∑ k ∈ range (r I), Sθ (t I k))) (ae_of_all _ fun σ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hC σ) (exp_le_exp.2 (hEbd σ)) (exp_pos _).le ((abs_nonneg _).trans (hC σ))
  rw [integral_pi_eq_integral_integral_piEquivPiSubtypeProd_symm _ (· ∉ A) hint]
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)
  have h : dilutedEnergy p θ r t (e.symm (ρ, τ)) =
      dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ +
        dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t (e.symm (ρ, τ)) := by
    rw [dilutedEnergy_eq_restrict_add p θ r t _ A]
    congr 2
    funext j
    exact piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) _ ρ τ j
  rw [h, exp_add]
  ring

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
          exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) /
      (∫ ρ, ∫ τ, exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, τ)))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) := by
  have hEm := measurable_dilutedEnergy p hθm r t
  have hEm' := measurable_dilutedEnergy p hθm (r ∘ restrictClause A) (t ∘ restrictClause A)
  have hZ : 0 < ∫ σ, exp (dilutedEnergy p θ r t σ) ∂(Measure.pi fun _ : ι => η) :=
    integral_exp_pos_of_ae_le hEm.aemeasurable (ae_of_all _ fun σ =>
      le_of_abs_le (abs_dilutedEnergy_le p θ r t hθ univ σ))
  have hZ' : 0 < ∫ ρ, exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ)
      ∂(Measure.pi fun _ : {j // j ∉ A} => η) :=
    integral_exp_pos_of_ae_le hEm'.aemeasurable (ae_of_all _ fun ρ =>
      le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ ρ))
  have hA := integral_mul_exp_dilutedEnergy_eq_integral_cavity p hθm hθ η r t A hf hC
  have hA1 := integral_mul_exp_dilutedEnergy_eq_integral_cavity p hθm hθ η r t A
    (g := fun _ => 1) measurable_const (C := 1) (fun _ => by simp)
  simp only [one_mul] at hA1
  rw [integral_tilted, integral_tilted, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have e1 : ∫ σ, exp (dilutedEnergy p θ r t σ) * f σ ∂(Measure.pi fun _ : ι => η) =
      ∫ σ, f σ * exp (dilutedEnergy p θ r t σ) ∂(Measure.pi fun _ : ι => η) :=
    integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _)
  have e2 : ∀ H : ({j // j ∉ A} → X) → ℝ, ∫ ρ, exp (dilutedEnergy p θ
        (r ∘ restrictClause A) (t ∘ restrictClause A) ρ) * H ρ
        ∂(Measure.pi fun _ : {j // j ∉ A} => η) = ∫ ρ, H ρ * exp (dilutedEnergy p θ
        (r ∘ restrictClause A) (t ∘ restrictClause A) ρ) ∂(Measure.pi fun _ : {j // j ∉ A} => η) :=
    fun H => integral_congr_ae (ae_of_all _ fun ρ => mul_comm _ _)
  simp only [e2]
  rw [e1, hA, hA1]
  rw [div_div_div_cancel_right₀ hZ'.ne']

end SpinGlasses
