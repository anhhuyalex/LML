/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Change of coordinates in a quenched replica average

`integral_integral_tilted_comp_of_map_eq` transports a quenched Gibbs average along measurable
maps of the disorder and of the base space. The replica version applies it to the product
space of `R` replicas, whose Gibbs law is the tilt of the product law by the summed energy.

* `MeasureTheory.integral_tilted_comp_of_map_eq`: an observable of `T` has the same average under
  `μ.tilted (e ∘ T)` as under `ν.tilted e`, if `T` pushes `μ` to `ν`;
* `MeasureTheory.integral_integral_tilted_comp_of_map_eq`: the nested (quenched) statement;
* `MeasureTheory.integral_integral_pi_tilted_comp_of_map_eq`: the replica statement;
* `MeasureTheory.integrable_and_integral_integral_pi_tilted_comp_of_measurePreserving`: the same for
  a disorder `(z₁, z₂)`, with the integrability of the average over `z₂`;
* `MeasureTheory.tilted_eq_map_of_comp_equiv`: the Gibbs law of a symmetric energy is the image of
  the original one;
* `MeasureTheory.integral_integral_pi_tilted_comp_equiv`: the master symmetry statement for
  measure-preserving measurable equivalences of the disorder and of the base space, with no
  measurability or integrability hypothesis on the energy or the observable. The one-replica
  statement `integral_integral_tilted_comp_equiv` and the site and constraint symmetries of the
  SK, perceptron and smart-path models are one-line corollaries.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- Integrals against a tilted measure along a measurable map: if the energy factors through `T`
and `T` pushes `μ` to `ν`, an observable of `T` has the same average under `μ.tilted (e ∘ T)` as
the observable has under `ν.tilted e`. -/
theorem integral_tilted_comp_of_map_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {T : A → B} (hT : Measurable T) (hmap : μ.map T = ν)
    {e φ : B → ℝ} (he : Measurable e) (hφ : Measurable φ) :
    ∫ a, φ (T a) ∂μ.tilted (e ∘ T) = ∫ b, φ b ∂ν.tilted e := by
  have hm := map_tilted_comp_of_aemeasurable (μ := μ) hT.aemeasurable (e := e)
    (by rw [hmap]; exact he.aemeasurable)
  rw [hmap] at hm
  rw [← hm, integral_map (hT.aemeasurable.mono_ac (tilted_absolutelyContinuous _ _))
    (hm ▸ hφ.aestronglyMeasurable)]

/-- **Reduction of a nested tilted average to coordinates.** If `T_z`, `T_ξ` push `ρ`, `ν` to
`ρ₀`, `ν₀`, then the average over `z` of the `ν.tilted (γ ∘ (T_z z, T_ξ ·))`-average of
`h (T_z z, T_ξ ·)` is the same average computed on the coordinate spaces. -/
theorem integral_integral_tilted_comp_of_map_eq {Z Ξ Z₀ Ξ₀ : Type*} [MeasurableSpace Z]
    [MeasurableSpace Ξ] [MeasurableSpace Z₀] [MeasurableSpace Ξ₀] {ρ : Measure Z} {ν : Measure Ξ}
    {ρ₀ : Measure Z₀} {ν₀ : Measure Ξ₀}
    {Tz : Z → Z₀} {Tξ : Ξ → Ξ₀} (hTz : Measurable Tz) (hTξ : Measurable Tξ)
    (hρ : ρ.map Tz = ρ₀) (hν : ν.map Tξ = ν₀) {h γ : Z₀ → Ξ₀ → ℝ}
    (hh : Measurable fun p : Z₀ × Ξ₀ => h p.1 p.2) (hγ : Measurable fun p : Z₀ × Ξ₀ => γ p.1 p.2) :
    ∫ z, ∫ ξ, h (Tz z) (Tξ ξ) ∂ν.tilted (fun ξ => γ (Tz z) (Tξ ξ)) ∂ρ =
      ∫ z, ∫ ξ, h z ξ ∂ν₀.tilted (γ z) ∂ρ₀ := by
  have hin : ∀ z, ∫ ξ, h (Tz z) (Tξ ξ) ∂ν.tilted (fun ξ => γ (Tz z) (Tξ ξ)) =
      ∫ ξ, h (Tz z) ξ ∂ν₀.tilted (γ (Tz z)) := fun z =>
    integral_tilted_comp_of_map_eq (e := γ (Tz z)) (φ := h (Tz z)) hTξ hν
      (hγ.comp (measurable_const.prodMk measurable_id))
      (hh.comp (measurable_const.prodMk measurable_id))
  simp_rw [hin]
  have hm : Measurable fun z => ∫ ξ, h z ξ ∂ν₀.tilted (γ z) :=
    measurable_integral_tilted_dep hγ hh
  rw [← hρ, integral_map hTz.aemeasurable (hρ ▸ hm.aestronglyMeasurable)]

/-- **Change of coordinates in a quenched replica average.** If `Tz`, `Tξ` push the disorder law
`ρ` and the base law `ν` to `ρ₀` and `ν₀`, then the `ρ`-average of the `R`-replica average of
`h (Tz z) (Tξ ∘ τ)` for the Gibbs law with energy `γ (Tz z) (Tξ ξ)` equals the same average computed
on the coordinate spaces. This is `integral_integral_tilted_comp_of_map_eq` for `R` replicas. -/
theorem integral_integral_pi_tilted_comp_of_map_eq {Z Ξ Z₀ Ξ₀ R : Type*} [MeasurableSpace Z]
    [MeasurableSpace Ξ] [MeasurableSpace Z₀] [MeasurableSpace Ξ₀] [Fintype R] {ρ : Measure Z}
    {ν : Measure Ξ} {ρ₀ : Measure Z₀} {ν₀ : Measure Ξ₀} [SigmaFinite ν] [SigmaFinite ν₀]
    {Tz : Z → Z₀} {Tξ : Ξ → Ξ₀} (hTz : Measurable Tz) (hTξ : Measurable Tξ)
    (hρ : ρ.map Tz = ρ₀) (hν : ν.map Tξ = ν₀) {h : Z₀ → (R → Ξ₀) → ℝ} {γ : Z₀ → Ξ₀ → ℝ}
    (hh : Measurable fun p : Z₀ × (R → Ξ₀) => h p.1 p.2)
    (hγ : Measurable fun p : Z₀ × Ξ₀ => γ p.1 p.2) :
    ∫ z, ∫ τ, h (Tz z) (fun r => Tξ (τ r))
        ∂(Measure.pi fun _ : R => ν.tilted fun ξ => γ (Tz z) (Tξ ξ)) ∂ρ =
      ∫ z, ∫ τ, h z τ ∂(Measure.pi fun _ : R => ν₀.tilted (γ z)) ∂ρ₀ := by
  have hpi : (Measure.pi fun _ : R => ν).map (fun τ r => Tξ (τ r)) =
      Measure.pi fun _ : R => ν₀ := by
    have : SigmaFinite (ν.map Tξ) := hν ▸ inferInstance
    rw [Measure.pi_map_pi (fun _ => hTξ.aemeasurable), hν]
  have hTξ' : Measurable fun (τ : R → Ξ) (r : R) => Tξ (τ r) :=
    measurable_pi_iff.2 fun r => hTξ.comp (measurable_pi_apply r)
  have hγ' : Measurable fun p : Z₀ × (R → Ξ₀) => ∑ r, γ p.1 (p.2 r) :=
    Finset.measurable_sum _ fun r _ =>
      hγ.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have h1 := integral_integral_tilted_comp_of_map_eq (ρ := ρ) (ν := Measure.pi fun _ : R => ν)
    (ρ₀ := ρ₀) (ν₀ := Measure.pi fun _ : R => ν₀) (Tz := Tz)
    (Tξ := fun (τ : R → Ξ) (r : R) => Tξ (τ r)) hTz hTξ' hρ hpi (h := h)
    (γ := fun z₀ σ => ∑ r, γ z₀ (σ r)) hh hγ'
  simp only [pi_tilted_eq_tilted_pi]
  exact h1

/-- **Change of coordinates in a quenched replica average, with part of the disorder integrated
last.** Let the disorder be a pair `(z₁, z₂)`, and let `Tz` and `Tξ` be measure preserving. For a
bounded observable `h`, the average over `z₂` of the `R`-replica average of
`h (Tz (z₁, z₂)) (Tξ ∘ τ)` is an integrable function of `z₁`, and its `z₁`-average is the replica
average of `h` on the coordinate spaces. -/
theorem integrable_and_integral_integral_pi_tilted_comp_of_measurePreserving
    {Z₁ Z₂ Ξ Z₀ Ξ₀ R : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace Ξ]
    [MeasurableSpace Z₀] [MeasurableSpace Ξ₀] [Fintype R] {ρ₁ : Measure Z₁} {ρ₂ : Measure Z₂}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {ν : Measure Ξ} {ρ₀ : Measure Z₀} {ν₀ : Measure Ξ₀}
    [IsFiniteMeasure ν] [SigmaFinite ν₀] {Tz : Z₁ × Z₂ → Z₀} {Tξ : Ξ → Ξ₀}
    (hTz : MeasurePreserving Tz (ρ₁.prod ρ₂) ρ₀) (hTξ : MeasurePreserving Tξ ν ν₀)
    {h : Z₀ → (R → Ξ₀) → ℝ} {γ : Z₀ → Ξ₀ → ℝ}
    (hh : Measurable fun p : Z₀ × (R → Ξ₀) => h p.1 p.2)
    (hγ : Measurable fun p : Z₀ × Ξ₀ => γ p.1 p.2) {C : ℝ} (hC : ∀ z τ, |h z τ| ≤ C) :
    Integrable (fun z₁ => ∫ z₂, ∫ τ, h (Tz (z₁, z₂)) (fun r => Tξ (τ r))
        ∂(Measure.pi fun _ : R => ν.tilted fun ξ => γ (Tz (z₁, z₂)) (Tξ ξ)) ∂ρ₂) ρ₁ ∧
      ∫ z₁, ∫ z₂, ∫ τ, h (Tz (z₁, z₂)) (fun r => Tξ (τ r))
          ∂(Measure.pi fun _ : R => ν.tilted fun ξ => γ (Tz (z₁, z₂)) (Tξ ξ)) ∂ρ₂ ∂ρ₁ =
        ∫ z, ∫ τ, h z τ ∂(Measure.pi fun _ : R => ν₀.tilted (γ z)) ∂ρ₀ := by
  have hTξ' : Measurable fun p : (Z₁ × Z₂) × (R → Ξ) => fun r => Tξ (p.2 r) :=
    measurable_pi_iff.2 fun r =>
      hTξ.measurable.comp ((measurable_pi_apply r).comp measurable_snd)
  have hint := integrable_integral_pi_tilted_of_norm_le (ι := R) (μ := ν) (P := ρ₁.prod ρ₂)
    (E := fun z ξ => γ (Tz z) (Tξ ξ)) (G := fun z τ => h (Tz z) fun r => Tξ (τ r))
    (hγ.comp ((hTz.measurable.comp measurable_fst).prodMk (hTξ.measurable.comp measurable_snd)))
    (hh.comp ((hTz.measurable.comp measurable_fst).prodMk hTξ')).stronglyMeasurable (M := C)
    fun z τ => (Real.norm_eq_abs _).trans_le (hC _ _)
  exact ⟨hint.integral_prod_left, (integral_prod _ hint).symm.trans
    (integral_integral_pi_tilted_comp_of_map_eq hTz.measurable hTξ.measurable hTz.map_eq
      hTξ.map_eq hh hγ)⟩

/-- **Transport of a Gibbs law along a symmetry.** If `ψ` is a measure-preserving measurable
equivalence of the base space and `E' ∘ ψ = E`, the Gibbs law of `E'` is the image of that of `E`
under `ψ`. -/
theorem tilted_eq_map_of_comp_equiv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ψ : α ≃ᵐ α) (hμ : MeasurePreserving ψ μ μ) {E E' : α → ℝ} (hE : ∀ a, E' (ψ a) = E a) :
    μ.tilted E' = (μ.tilted E).map ψ := by
  rw [map_tilted_measurableEquiv ψ hμ]
  congr 1
  funext a
  rw [Function.comp_apply, ← hE (ψ.symm a), MeasurableEquiv.apply_symm_apply]

/-- **Master symmetry of a disorder-averaged replica Gibbs average.** Let `φ` and `ψ` be measurable
equivalences of the disorder space and of the base space that preserve `P` and `μ` and leave the
energy invariant, `E (φ ω) (ψ a) = E ω a`. Then two `R`-replica observables related by
`H (φ ω) (ψ ∘ σ) = H' ω σ` have the same disorder average of their Gibbs averages. The base law
`μ` is arbitrary and neither the energy nor the observables need to be measurable, because the
inner Gibbs law is transported exactly (the tilted law of `E (φ ω)` is the image of that of
`E ω` under `ψ`) and the outer integral by `MeasurePreserving.integral_comp'`. -/
theorem integral_integral_pi_tilted_comp_equiv {Ω α R V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α}
    {P : Measure Ω} {E : Ω → α → ℝ} (φ : Ω ≃ᵐ Ω) (ψ : α ≃ᵐ α)
    (hP : MeasurePreserving φ P P) (hμ : MeasurePreserving ψ μ μ)
    (hE : ∀ ω a, E (φ ω) (ψ a) = E ω a) {H H' : Ω → (R → α) → V}
    (hH : ∀ ω σ, H (φ ω) (fun r => ψ (σ r)) = H' ω σ) :
    ∫ ω, ∫ σ, H ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P =
      ∫ ω, ∫ σ, H' ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  rw [← hP.integral_comp' (fun ω => ∫ σ, H ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [tilted_eq_map_of_comp_equiv ψ hμ (hE ω), integral_pi_map_equiv _ ψ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ => hH ω σ)

end MeasureTheory
